//! Independent statements of the driver contracts, observations and theorem.
//! The equations below apply to arbitrary arguments, including states outside the driver invariant.
//! The further operational consequences explicitly list their preconditions. The protocol model
//! and ReFlex library have their own definitions. These checks do not establish equivalence to upstream.
use vstd::prelude::*;
use super::reference::*;
use super::types::*;
use super::view::*;
use super::votekeeper::tally::*;
use super::votekeeper::evidence::{EvidenceMap as VoteEvidenceMap, MAX_EVIDENCE_PER_VALIDATOR, equivocates, with_pair, has_pair, same_vote, same_pair};
use super::map::{VecMap, VecSet, find, at, keyed};
use super::votekeeper::count::{VoteCount, count_ok};
use super::votekeeper::round_votes::{RoundVotes, votes_ok};
use super::votekeeper::round_weights::{RoundWeights, weights_ok};
use super::votekeeper::keeper::{Output as VKOutput, PerRound, VoteKeeper, vote_applied, answer, backed, votes_for, in_pairs, skips, two_thirds, threshold_of, output_of, says_of};
use super::state_machine::state_machine::{after, no_timers, next_of, Next, fresh, again, pol_ok, vote_out, prop_out};
use super::state_machine::state::{State as RoundState, *};
use super::state_machine::input::Input as RoundInput;
use super::state_machine::output::Output as RoundOutput;
use super::driver::input::Input;
use super::driver::output::*;
use super::driver::error::Error;
use super::driver::proposal_keeper::*;
use super::driver::model::*;
use super::driver::coupling::*;
use super::driver::settled::*;
use super::driver::claims::*;
use super::driver::driver::{Driver, begun};
use super::machine::*;
use super::shown::*;
use super::memory::*;
use super::exec_bridge::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, Msg, Out, Kind, Clock, At, power, total, quorum, one_correct, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label, init_node};
use crate::protocol::Tendermint::dist::*;
use crate::protocol::Tendermint::safety::*;
use crate::protocol::Tendermint::ghost_log::{Tm, Who, state_of, outs, ins, rules, log_ok};

verus! {

// ---------------------------------------------------------------
// How the port's values are read
// ---------------------------------------------------------------

/// Rounds, votes, proposals, powers: every field, each at its own place.
pub proof fn views_fixed<Ctx: Context>(r: Round, v: Vote<Ctx>, p: Proposal<Ctx>, x: Ctx::Value, vals: Seq<Validator<Ctx::Address>>, i: int, th: ThresholdParam, w: int, all: int)
    ensures
        rv(r) == (match r { Round::Nil => -1int, Round::Some(q) => q as int }),
        kindv(VoteType::Prevote) == Kind::Prevote, kindv(VoteType::Precommit) == Kind::Precommit,
        idv(v.value) == (match v.value { NilOrVal::Nil => None, NilOrVal::Val(id) => Some(id) }),
        vote_v::<Ctx>(v) == (t::Vote::<Sh<Ctx>> { kind: kindv(v.typ), height: v.height, round: rv(v.round), id: idv(v.value), from: v.validator_address }),
        prop_v::<Ctx>(p) == (t::Prop::<Sh<Ctx>> { height: p.height, round: rv(p.round), value: p.value, pol: rv(p.pol_round), from: p.validator_address }),
        <Sh<Ctx> as Dom>::id(x) == x.spec_id(), pid::<Ctx>(p) == p.value.spec_id(),
        powers(vals).len() == vals.len(), 0 <= i < vals.len() ==> powers(vals)[i] == (vals[i].address, vals[i].voting_power as nat),
        met(th, w, all) == (w * th.denominator > all * th.numerator),
{
}

/// These are all the calls there are of a machine, all the inputs and outputs of the driver, of the state machine and of the vote keeper, and all the values of
/// the small types: what this file says kind by kind, it says of everything.
pub proof fn kinds_fixed<Ctx: Context>(k: Call<Ctx>, m: Input<Ctx>, o: Output<Ctx>, e: Error<Ctx>, x: RoundInput<Ctx>, y: RoundOutput<Ctx>, a: VKOutput<ValueId<Ctx>>, s: StoreProposalResult<Ctx>,
    r: Round, id: NilOrVal<ValueId<Ctx>>, th: Threshold<ValueId<Ctx>>, vt: VoteType, ok: Validity, step: Step, tk: TimeoutKind, ct: RoundCertificateType)
    ensures
        k is Process || k is CompareVote || k is RecordProposals || k is TakeVoteEvidence || k is TakeProposalEvidence,
        m is NewRound || m is ProposeValue || m is Proposal || m is Vote || m is CommitCertificate || m is PolkaCertificate || m is TimeoutElapsed || m is SyncDecision,
        o is NewRound || o is Propose || o is Vote || o is Decide || o is ScheduleTimeout || o is GetValue,
        e is NoProposer || e is ProposerNotFound || e is ValidatorNotFound || e is InvalidProposalHeight || e is InvalidVoteHeight || e is InvalidCertificateHeight || e is CertificateNotFound,
        x is NoInput || x is NewRound || x is ProposeValue || x is Proposal || x is InvalidProposal || x is ProposalAndPolkaPrevious || x is InvalidProposalAndPolkaPrevious || x is PolkaAny
            || x is PolkaNil || x is ProposalAndPolkaCurrent || x is PrecommitAny || x is ProposalAndPrecommitValue || x is SkipRound || x is TimeoutPropose || x is TimeoutPrevote || x is TimeoutPrecommit,
        y is NewRound || y is Proposal || y is Vote || y is ScheduleTimeout || y is GetValueAndScheduleTimeout || y is Decision,
        a is PolkaAny || a is PolkaNil || a is PolkaValue || a is PrecommitAny || a is PrecommitValue || a is SkipRound,
        s is Stored || s is Equivocation,
        r is Nil || r is Some, id is Nil || id is Val, th is Unreached || th is Any || th is Nil || th is Value,
        vt == VoteType::Prevote || vt == VoteType::Precommit, ok == Validity::Valid || ok == Validity::Invalid,
        step == Step::Unstarted || step == Step::Propose || step == Step::Prevote || step == Step::Precommit || step == Step::Commit,
        tk is Propose || tk is Prevote || tk is Precommit || tk is Rebroadcast || tk is FinalizeHeight, ct == RoundCertificateType::Skip || ct == RoundCertificateType::Precommit,
{
}

pub proof fn standard_fixed(p: ThresholdParams)
    ensures standard(p) == (p.quorum.numerator == 2 && p.quorum.denominator == 3 && p.honest.numerator == 1 && p.honest.denominator == 3),
{
}

/// The outputs: what the specification's process hands out, with every field of the driver's.
pub proof fn outputs_fixed<Ctx: Context>(h: Ctx::Height, o: Output<Ctx>, os: Seq<Output<Ctx>>, xs: Seq<Out<Sh<Ctx>>>, i: int, k: TimeoutKind)
    ensures
        lower::<Ctx>(o) == (match o {
            Output::NewRound(_, r) => Out::NewRound(rv(r)),
            Output::Propose(p) => Out::Net(Msg::Prop(prop_v::<Ctx>(p))),
            Output::Vote(v) => Out::Net(Msg::Vote(vote_v::<Ctx>(v))),
            Output::Decide(r, p) => Out::Decide(rv(r), prop_v::<Ctx>(p)),
            Output::ScheduleTimeout(x) => Out::Schedule(match x.kind { TimeoutKind::Propose => Clock::Propose, TimeoutKind::Prevote => Clock::Prevote, _ => Clock::Precommit }, rv(x.round)),
            Output::GetValue(_, r, _) => Out::GetValue(rv(r)),
        }),
        lower_all::<Ctx>(os).len() == os.len(), 0 <= i < os.len() ==> lower_all::<Ctx>(os)[i] == lower::<Ctx>(os[i]),
        exactly::<Ctx>(h, os, xs) == (os == raise_all::<Ctx>(h, xs) && lower_all::<Ctx>(os) == xs),
        exactly::<Ctx>(h, os, xs) ==> os.len() == xs.len(),
        // the fields the specification's outputs do not have
        exactly::<Ctx>(h, os, xs) && 0 <= i < os.len() ==> lower::<Ctx>(os[i]) == xs[i] && match os[i] {
            Output::NewRound(g, _) => g == h,
            Output::Vote(v) => v.extension is None,
            Output::ScheduleTimeout(x) => x.kind == TimeoutKind::Propose || x.kind == TimeoutKind::Prevote || x.kind == TimeoutKind::Precommit,
            Output::GetValue(g, r, x) => g == h && x.kind == TimeoutKind::Propose && x.round == r,
            Output::Propose(_) | Output::Decide(_, _) => true,
        },
{
    if exactly::<Ctx>(h, os, xs) && 0 <= i < os.len() {
        assert(os[i] == raise::<Ctx>(h, xs[i]));
        assert(lower_all::<Ctx>(os)[i] == lower::<Ctx>(os[i]));
    }
}

/// The round state is the specification's: step, lock, valid value, decision and timers.
pub proof fn state_fixed<Ctx: Context>(rs: RoundState<Ctx>, s: Node<Sh<Ctx>>)
    ensures same::<Ctx>(rs, s) == ({
        let at = |x: Option<RoundValue<Ctx::Value>>| match x { Some(v) => Some(At::<Sh<Ctx>> { value: v.value, round: rv(v.round) }), None => None };
        &&& s.step == (match rs.step {
            Step::Unstarted => n::Step::Unstarted, Step::Propose => n::Step::Propose, Step::Prevote => n::Step::Prevote, Step::Precommit => n::Step::Precommit, Step::Commit => n::Step::Commit })
        &&& s.locked == at(rs.locked) && s.valid == at(rs.valid) && s.decision == at(rs.decision)
        &&& s.timers == timers_v(rs.scheduled_timeouts)
        &&& rs.decision is Some <==> rs.step == Step::Commit
    }),
        timers_v(rs.scheduled_timeouts).contains(Clock::Propose) == (rs.scheduled_timeouts.bits & 1u8 != 0),
        timers_v(rs.scheduled_timeouts).contains(Clock::Prevote) == (rs.scheduled_timeouts.bits & 2u8 != 0),
        timers_v(rs.scheduled_timeouts).contains(Clock::Precommit) == (rs.scheduled_timeouts.bits & 4u8 != 0),
        // a timer that the round state has is a timer that the specification's process set
        rs.scheduled_timeouts.has(TimeoutKind::Propose) == timers_v(rs.scheduled_timeouts).contains(Clock::Propose),
        rs.scheduled_timeouts.has(TimeoutKind::Prevote) == timers_v(rs.scheduled_timeouts).contains(Clock::Prevote),
        rs.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs.scheduled_timeouts).contains(Clock::Precommit),
        !rs.scheduled_timeouts.has(TimeoutKind::Rebroadcast), forall|x: u128| !#[trigger] rs.scheduled_timeouts.has(TimeoutKind::FinalizeHeight(x)),
{
}

// ---------------------------------------------------------------
// Maps and counters
// ---------------------------------------------------------------

/// What a map is read as holding for a key is the entry with that key, and a set has its items.
pub proof fn maps_fixed<K, V>(m: VecMap<K, V>, k: K, v: V)
    where K: Leaf
    ensures
        m.wf() == forall|i: int, j: int| 0 <= i < j < m.entries@.len() ==> (#[trigger] m.entries@[i]).0 != (#[trigger] m.entries@[j]).0,
        m.wf() ==> (m.spec_get(k) == Some(v)) == m.entries@.contains((k, v)),
        m.spec_get(k) is None == forall|i: int| 0 <= i < m.entries@.len() ==> (#[trigger] m.entries@[i]).0 != k,
        m.wf() && m.spec_get(k) is Some ==> m.entries@.contains((k, m.spec_get(k)->Some_0)),
{
    let e = m.entries@;
    super::map::lemma_find(e, k);
    if forall|i: int, j: int| 0 <= i < j < e.len() ==> (#[trigger] e[i]).0 != (#[trigger] e[j]).0 {
        assert forall|i: int, j: int| 0 <= i < e.len() && 0 <= j < e.len() && i != j implies (#[trigger] e[i]).0 != (#[trigger] e[j]).0 by { if j < i { assert(e[j].0 != e[i].0); } }
    }
    if m.wf() {
        if e.contains((k, v)) { let i = choose|i: int| 0 <= i < e.len() && e[i] == (k, v); super::map::lemma_at(e, i); }
        if m.spec_get(k) is Some { let i = super::map::find(e, k); assert(e[i] == (k, m.spec_get(k)->Some_0)); }
    }
}

pub proof fn sets_fixed<K>(s: VecSet<K>, k: K)
    where K: Leaf
    ensures s.has(k) == s.items@.contains(k),
{
}

/// The sum of a map's weights.
pub proof fn sums_fixed<K>(e: Seq<(K, u64)>, x: (K, u64))
    ensures weight_sum(Seq::<(K, u64)>::empty()) == 0, weight_sum(e.push(x)) == weight_sum(e) + x.1,
{
    assert(e.push(x).drop_last() =~= e);
}

/// The counters count the votes that are stored: each value has the voting power of the validators that voted for it, each validator once.
pub proof fn counters_fixed<Ctx: Context>(c: VoteCount<Ctx>, b: RoundVotes<Ctx>, w: RoundWeights<Ctx::Address>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, n: nat)
    ensures
        c.values_weights.wf() == c.values_weights.value_weights.wf(),
        c.values_weights.wt(id) == (if c.values_weights.value_weights.spec_get(id) is Some { c.values_weights.value_weights.spec_get(id)->Some_0 as nat } else { 0 }),
        count_ok::<Ctx>(c, vals, kv, k) == {
            &&& c.values_weights.wf()
            &&& forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] c.values_weights.wt(id) == power(vals, casts::<Ctx>(kv, k, id))
            &&& forall|a: Ctx::Address| #[trigger] c.validator_addresses.has(a) == voted::<Ctx>(kv, k)(a)
        },
        votes_ok::<Ctx>(b, vals, kv) == (count_ok::<Ctx>(b.prevotes, vals, kv, VoteType::Prevote) && count_ok::<Ctx>(b.precommits, vals, kv, VoteType::Precommit)),
        weights_ok::<Ctx>(w, vals, kv) == {
            &&& w.map.wf()
            &&& forall|a: Ctx::Address| (#[trigger] w.map.spec_get(a)) is Some <==> seen::<Ctx>(kv)(a)
            &&& forall|a: Ctx::Address| (#[trigger] w.map.spec_get(a)) matches Some(x) ==> vals.contains((a, x as nat))
        },
        tally::<Ctx>(vals, kv, k, id) == power(vals, casts::<Ctx>(kv, k, id)), tally_any::<Ctx>(vals, kv, k) == power(vals, voted::<Ctx>(kv, k)),
        weighs(vals, a, n) == vals.contains((a, n)), distinct(vals) == forall|i: int, j: int| 0 <= i < j < vals.len() ==> (#[trigger] vals[i]).0 != (#[trigger] vals[j]).0,
{
    assert forall|a: Ctx::Address, n: nat| #[trigger] weighs(vals, a, n) == vals.contains((a, n)) by {}
}

/// A round's votes, their counts and what was told of them agree; so do a validator's pairs and what the evidence is.
pub proof fn rounds_fixed<Ctx: Context>(p: PerRound<Ctx>, vals: Seq<(Ctx::Address, nat)>, r: Round, e: VoteEvidenceMap<Ctx>, d: EvidenceMap<Ctx>)
    ensures
        p.wf(vals, r) == {
            &&& one_each::<Ctx>(p.received_votes@) && forall|i: int| 0 <= i < p.received_votes@.len() ==> (#[trigger] p.received_votes@[i]).message.round == r
            &&& votes_ok::<Ctx>(p.votes, vals, p.received_votes@) && weights_ok::<Ctx>(p.addresses_weights, vals, p.received_votes@)
        },
        p.sound(vals, r) == {
            // what was told has what `backed` asks for behind it
            &&& forall|o: VKOutput<ValueId<Ctx>>| #[trigger] p.emitted_outputs.has(o) ==> backed::<Ctx>(vals, p.received_votes@, r, o)
            &&& forall|id: ValueId<Ctx>| 3 * (#[trigger] tally::<Ctx>(vals, p.received_votes@, VoteType::Prevote, NilOrVal::Val(id))) > 2 * total(vals) ==> p.polka_certificate is Some
        },
        e.wf() == {
            &&& e.map.wf()
            &&& forall|a: Ctx::Address, i: int| 0 <= i < e.pairs(a).len() ==> {
                    let (v, w) = ((#[trigger] e.pairs(a)[i]).0.message, e.pairs(a)[i].1.message);
                    v.validator_address == a && w.validator_address == a && v.typ == w.typ && v.round == w.round && v.value != w.value
                }
            &&& forall|a: Ctx::Address| (#[trigger] e.pairs(a)).len() <= 3
            &&& forall|a: Ctx::Address| (#[trigger] e.map.spec_get(a)) matches Some(v) ==> v@.len() > 0
        },
        d.wf() == {
            &&& d.map.wf() && forall|a: Ctx::Address| (#[trigger] d.pairs(a)).len() <= 3
            &&& forall|a: Ctx::Address| (#[trigger] d.map.spec_get(a)) matches Some(v) ==> v@.len() > 0
        },
{
    assert forall|a: Ctx::Address, i: int| #![trigger e.pairs(a)[i]] equivocates::<Ctx>(e.pairs(a)[i], a) == ({
        let (v, w) = (e.pairs(a)[i].0.message, e.pairs(a)[i].1.message);
        v.validator_address == a && w.validator_address == a && v.typ == w.typ && v.round == w.round && v.value != w.value
    }) by {}
}

/// The keepers' soundness, which every contract asks for and gives back.
pub proof fn sane_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>)
    ensures
        vk.wf() == {
            &&& standard(vk.threshold_params) && vk.per_round.wf() && vk.commit_certificates.wf() && vk.evidence.wf()
            &&& forall|r: Round| (#[trigger] vk.per_round.spec_get(r)) matches Some(p) ==> p.wf(powers(vk.validator_set.vals()), r) && p.sound(powers(vk.validator_set.vals()), r)
            &&& forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) matches Some(c) ==> c.round == r
        },
        pk.wf() == (pk.per_round.wf() && pk.evidence.wf()),
{
}

/// No timer of a round is set exactly when `has` says so of every kind.
pub proof fn no_timer_fixed(t: ScheduledTimeouts)
    ensures no_timers(t) == (!t.has(TimeoutKind::Propose) && !t.has(TimeoutKind::Prevote) && !t.has(TimeoutKind::Precommit)),
{
    if !t.has(TimeoutKind::Propose) && !t.has(TimeoutKind::Prevote) && !t.has(TimeoutKind::Precommit) {
        assert forall|k: TimeoutKind| !#[trigger] t.has(k) by {}
    }
}

// ---------------------------------------------------------------
// What the keepers hold
// ---------------------------------------------------------------

/// What the keepers are read as holding is what they hold.
pub proof fn keepers_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, r: Round, a: Ctx::Address, o: VKOutput<ValueId<Ctx>>, j: int)
    requires vk.per_round.wf(), pk.per_round.wf(), vk.commit_certificates.wf(), vk.evidence.map.wf(), pk.evidence.map.wf(),
    ensures
        vk.vals() == powers(vk.validator_set.vals()),
        0 <= j < vk.per_round.entries@.len() ==> vk.kv(vk.per_round.entries@[j].0) == vk.per_round.entries@[j].1.received_votes@
            && vk.said(vk.per_round.entries@[j].0, o) == vk.per_round.entries@[j].1.emitted_outputs.items@.contains(o)
            && vk.polka(vk.per_round.entries@[j].0) == vk.per_round.entries@[j].1.polka_certificate,
        (forall|i: int| 0 <= i < vk.per_round.entries@.len() ==> (#[trigger] vk.per_round.entries@[i]).0 != r) ==> vk.kv(r).len() == 0 && !vk.said(r, o) && vk.polka(r) is None,
        0 <= j < vk.commit_certificates.entries@.len() ==> vk.commit_certificates.spec_get(vk.commit_certificates.entries@[j].0) == Some(vk.commit_certificates.entries@[j].1),
        (forall|i: int| 0 <= i < vk.commit_certificates.entries@.len() ==> (#[trigger] vk.commit_certificates.entries@[i]).0 != r) ==> vk.commit_certificates.spec_get(r) is None,
        0 <= j < pk.per_round.entries@.len() ==> pk.props(pk.per_round.entries@[j].0) == pk.per_round.entries@[j].1.proposals@,
        (forall|i: int| 0 <= i < pk.per_round.entries@.len() ==> (#[trigger] pk.per_round.entries@[i]).0 != r) ==> pk.props(r).len() == 0,
        0 <= j < vk.evidence.map.entries@.len() ==> vk.evidence.pairs(vk.evidence.map.entries@[j].0) == vk.evidence.map.entries@[j].1@,
        (forall|i: int| 0 <= i < vk.evidence.map.entries@.len() ==> (#[trigger] vk.evidence.map.entries@[i]).0 != a) ==> vk.evidence.pairs(a).len() == 0,
        0 <= j < pk.evidence.map.entries@.len() ==> pk.evidence.pairs(pk.evidence.map.entries@[j].0) == pk.evidence.map.entries@[j].1@,
        (forall|i: int| 0 <= i < pk.evidence.map.entries@.len() ==> (#[trigger] pk.evidence.map.entries@[i]).0 != a) ==> pk.evidence.pairs(a).len() == 0,
{
    super::map::lemma_find(vk.per_round.entries@, r);
    super::map::lemma_find(vk.commit_certificates.entries@, r);
    super::map::lemma_find(pk.per_round.entries@, r);
    super::map::lemma_find(vk.evidence.map.entries@, a);
    super::map::lemma_find(pk.evidence.map.entries@, a);
    if 0 <= j < vk.per_round.entries@.len() { super::map::lemma_find(vk.per_round.entries@, vk.per_round.entries@[j].0); }
    if 0 <= j < vk.commit_certificates.entries@.len() { super::map::lemma_find(vk.commit_certificates.entries@, vk.commit_certificates.entries@[j].0); }
    if 0 <= j < pk.per_round.entries@.len() { super::map::lemma_find(pk.per_round.entries@, pk.per_round.entries@[j].0); }
    if 0 <= j < vk.evidence.map.entries@.len() { super::map::lemma_find(vk.evidence.map.entries@, vk.evidence.map.entries@[j].0); }
    if 0 <= j < pk.evidence.map.entries@.len() { super::map::lemma_find(pk.evidence.map.entries@, pk.evidence.map.entries@[j].0); }
}

/// A sound vote keeper has a polka certificate for a round in which two thirds prevoted for a value, and lists a validator as an
/// equivocator only with evidence.
pub proof fn sound_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, r: Round, x: ValueId<Ctx>, a: Ctx::Address, i: int, j: int)
    requires vk.wf(), pk.wf(),
    ensures
        3 * power(vk.vals(), casts::<Ctx>(vk.kv(r), VoteType::Prevote, NilOrVal::Val(x))) > 2 * total(vk.vals()) ==> vk.polka(r) is Some,
        0 <= i < vk.kv(r).len() ==> vk.kv(r)[i].message.round == r,
        0 <= i < j < vk.kv(r).len() && vk.kv(r)[i].message.validator_address == vk.kv(r)[j].message.validator_address ==> vk.kv(r)[i].message.typ != vk.kv(r)[j].message.typ,
        vk.evidence.accused().contains(a) == (vk.evidence.pairs(a).len() > 0), pk.evidence.accused().contains(a) == (pk.evidence.pairs(a).len() > 0),
        0 <= i < j < vk.evidence.accused().len() ==> vk.evidence.accused()[i] != vk.evidence.accused()[j],
        0 <= i < j < pk.evidence.accused().len() ==> pk.evidence.accused()[i] != pk.evidence.accused()[j],
{
    vk.lemma_kv(r);
    vk.evidence.lemma_accused();
    pk.evidence.lemma_accused();
    if 3 * power(vk.vals(), casts::<Ctx>(vk.kv(r), VoteType::Prevote, NilOrVal::Val(x))) > 2 * total(vk.vals()) {
        assert(two_thirds(vk.vals(), tally::<Ctx>(vk.vals(), vk.kv(r), VoteType::Prevote, NilOrVal::Val(x))));
        if vk.kv(r).len() == 0 { lemma_power_none(vk.vals(), casts::<Ctx>(vk.kv(r), VoteType::Prevote, NilOrVal::Val(x))); }
    }
}

/// Where a validator's vote of a kind is stored. There is one, at most.
pub proof fn places_fixed<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType, a: Ctx::Address, i: int)
    ensures
        one_each::<Ctx>(kv) == forall|i: int, j: int| 0 <= i < j < kv.len() ==> !((#[trigger] kv[i]).message.typ == (#[trigger] kv[j]).message.typ && kv[i].message.validator_address == kv[j].message.validator_address),
        one_each::<Ctx>(kv) && 0 <= i < kv.len() && kv[i].message.typ == k && kv[i].message.validator_address == a ==> idx::<Ctx>(kv, k, a) == i,
        (forall|j: int| 0 <= j < kv.len() ==> !((#[trigger] kv[j]).message.typ == k && kv[j].message.validator_address == a)) ==> idx::<Ctx>(kv, k, a) < 0,
{
    lemma_idx::<Ctx>(kv, k, a);
    if 0 <= i < kv.len() && kv[i].message.typ == k && kv[i].message.validator_address == a { assert(is_vote::<Ctx>(kv[i], k, a)); }
}

/// Tallies: whose stored vote it is, and the exact thresholds.
pub proof fn tallies_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>, x: ValueId<Ctx>, a: Ctx::Address, w: nat)
    ensures
        casts::<Ctx>(kv, k, id)(a) == exists|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a) && kv[i].message.value == id,
        voted::<Ctx>(kv, k)(a) == exists|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a),
        seen::<Ctx>(kv)(a) == exists|i: int| 0 <= i < kv.len() && (#[trigger] kv[i]).message.validator_address == a,
        kv.len() > 0 ==> is_vote::<Ctx>(kv[0], k, a) == (kv[0].message.typ == k && kv[0].message.validator_address == a),
        reached::<Ctx>(vk, r, k, id) == quorum(vk.vals(), casts::<Ctx>(vk.kv(r), k, id)),
        reached_any::<Ctx>(vk, r, k) == quorum(vk.vals(), voted::<Ctx>(vk.kv(r), k)),
        skips::<Ctx>(vals, kv) == one_correct(vals, seen::<Ctx>(kv)),
        two_thirds(vals, w) == (3 * w > 2 * total(vals)),
        certified::<Ctx>(vk, r, x) == (vk.commit_certificates.spec_get(r) is Some && vk.commit_certificates.spec_get(r)->Some_0.value_id == x),
        member(vals, a) == exists|i: int| 0 <= i < vals.len() && (#[trigger] vals[i]).0 == a,
{
}

/// What the vote keeper has to say of the votes stored, in the paper's order of precedence.
pub proof fn says_fixed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, now: Round)
    ensures says_of::<Ctx>(vals, kv, v, now) == ({
        let m = v.message;
        let same = quorum(vals, casts::<Ctx>(kv, m.typ, m.value));
        let any = quorum(vals, voted::<Ctx>(kv, m.typ));
        let ahead = rv(m.round) > rv(now) && one_correct(vals, seen::<Ctx>(kv));
        if m.typ == VoteType::Precommit && same && m.value is Val { Some(VKOutput::PrecommitValue(m.value->Val_0)) }
        else if ahead { Some(VKOutput::SkipRound(m.round)) }
        else if !same && !any { None }
        else if m.typ == VoteType::Precommit { Some(VKOutput::PrecommitAny) }
        else if same { match m.value { NilOrVal::Nil => Some(VKOutput::PolkaNil), NilOrVal::Val(x) => Some(VKOutput::PolkaValue(x)) } }
        else { Some(VKOutput::PolkaAny) }
    }),
{
}

/// What stands behind an answer in round `r`: two thirds of the votes of its kind, or a third of the validators there.
pub proof fn backed_fixed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, r: Round, o: VKOutput<ValueId<Ctx>>)
    ensures
        backed::<Ctx>(vals, kv, r, o) == match o {
            VKOutput::PolkaAny | VKOutput::PolkaNil | VKOutput::PolkaValue(_) => quorum(vals, voted::<Ctx>(kv, VoteType::Prevote)),
            VKOutput::PrecommitAny | VKOutput::PrecommitValue(_) => quorum(vals, voted::<Ctx>(kv, VoteType::Precommit)),
            VKOutput::SkipRound(q) => q == r && one_correct(vals, seen::<Ctx>(kv)),
        },
        after(r) == (match r { Round::Nil => Round::Some(0), Round::Some(q) => Round::Some((q + 1) as u32) }),
{
}

/// The stored votes after one more: the first of a validator stays, unless a certificate contradicts it or the new one
/// brings an extension that was missing.
pub proof fn stored_votes_fixed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, over: bool, vs: Seq<SignedVote<Ctx>>, i: int)
    requires one_each::<Ctx>(kv),
    ensures
        0 <= i < kv.len() && is_vote::<Ctx>(kv[i], v.message.typ, v.message.validator_address) ==> {
            &&& conflicts::<Ctx>(kv, v) == (kv[i].message.value != v.message.value)
            &&& added::<Ctx>(kv, v, over) == (
                if (over && kv[i].message.value != v.message.value) || (kv[i].message.value == v.message.value && kv[i].message.extension is None && v.message.extension is Some) { kv.update(i, v) } else { kv })
        },
        (forall|j: int| 0 <= j < kv.len() ==> !#[trigger] is_vote::<Ctx>(kv[j], v.message.typ, v.message.validator_address)) ==> !conflicts::<Ctx>(kv, v) && added::<Ctx>(kv, v, over) == kv.push(v),
        pour::<Ctx>(vals, kv, Seq::empty()) == kv,
        pour::<Ctx>(vals, kv, vs.push(v)) == (if member(vals, v.message.validator_address) { added::<Ctx>(pour::<Ctx>(vals, kv, vs), v, true) } else { pour::<Ctx>(vals, kv, vs) }),
{
    lemma_idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
    assert(vs.push(v).drop_last() =~= vs);
}

/// The evidence a certificate's votes leave, vote by vote.
pub proof fn stored_pairs_fixed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, ps: Seq<DoubleVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, a: Ctx::Address, x: SignedVote<Ctx>, y: SignedVote<Ctx>)
    ensures
        pour_pairs::<Ctx>(vals, kv, ps, Seq::empty(), a) == ps,
        pour_pairs::<Ctx>(vals, kv, ps, vs.push(v), a) == ({
            let k = pour::<Ctx>(vals, kv, vs);
            let p = pour_pairs::<Ctx>(vals, kv, ps, vs, a);
            if v.message.validator_address == a && member(vals, a) && conflicts::<Ctx>(k, v) { with_pair(p, k[idx::<Ctx>(k, v.message.typ, a)], v) } else { p }
        }),
        with_pair(ps, x, y) == (if has_pair(ps, x, y) || ps.len() >= 3 { ps } else { ps.push((x, y)) }),
        in_pairs(ps, x) == exists|j: int| 0 <= j < ps.len() && (same_vote((#[trigger] ps[j]).0, x) || same_vote(ps[j].1, x)),
        MAX_EVIDENCE_PER_VALIDATOR == 3,
{
    assert(vs.push(v).drop_last() =~= vs);
}

/// The stored proposals after one more: each message once, with a verdict that only goes from invalid to valid.
pub proof fn stored_proposals_fixed<Ctx: Context>(ps: Props<Ctx>, p: SignedProposal<Ctx>, ok: Validity, i: int, pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures
        0 <= i < ps.len() && ps[i].0.message == p.message && (forall|j: int| 0 <= j < i ==> (#[trigger] ps[j]).0.message != p.message) ==>
            stored::<Ctx>(ps, p, ok) == (if ok == Validity::Valid && ps[i].1 == Validity::Invalid && !known::<Ctx>(ps, p.message, ok) { ps.update(i, (ps[i].0, ok)) } else { ps }),
        (forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).0.message != p.message) ==> stored::<Ctx>(ps, p, ok) == ps.push((p, ok)),
        known::<Ctx>(ps, p.message, ok) == exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0.message == p.message && ps[j].1 == ok,
        stored_result::<Ctx>(ps, p, ok) == ({
            let after = stored::<Ctx>(ps, p, ok);
            if known::<Ctx>(ps, p.message, ok) || after.len() <= 1 || after[0].0.message == p.message { StoreProposalResult::Stored } else { StoreProposalResult::Equivocation { existing: after[0].0, conflicting: p } }
        }),
        match first_for::<Ctx>(pk, r, id) {
            Some(x) => exists|j: int| 0 <= j < pk.props(r).len() && #[trigger] pk.props(r)[j] == x && pid::<Ctx>(x.0.message) == id && forall|m: int| 0 <= m < j ==> pid::<Ctx>((#[trigger] pk.props(r)[m]).0.message) != id,
            None => forall|j: int| 0 <= j < pk.props(r).len() ==> pid::<Ctx>((#[trigger] pk.props(r)[j]).0.message) != id,
        },
{
    lemma_place::<Ctx>(ps, p.message);
    lemma_place_id::<Ctx>(pk.props(r), id);
    if first_for::<Ctx>(pk, r, id) is Some {
        let j = place_id::<Ctx>(pk.props(r), id);
        assert(pk.props(r)[j] == first_for::<Ctx>(pk, r, id)->Some_0);
    }
}

pub proof fn recorded_fixed<Ctx: Context>(e: EvidenceMap<Ctx>, e_: EvidenceMap<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>, kept: bool)
    ensures evidence_added::<Ctx>(e, e_, x, y, kept) == ({
        let a = y.message.validator_address;
        let ps = e.pairs(a);
        let there = exists|i: int| 0 <= i < ps.len() && (((#[trigger] ps[i]).0.message == x.message && ps[i].1.message == y.message) || (ps[i].0.message == y.message && ps[i].1.message == x.message));
        &&& kept == (!there && ps.len() < 3)
        &&& e_.pairs(a) == (if kept { ps.push((x, y)) } else { ps })
        &&& forall|b: Ctx::Address| b != a ==> #[trigger] e_.pairs(b) == e.pairs(b)
    }),
{
}

// ---------------------------------------------------------------
// The premises
// ---------------------------------------------------------------

/// The signers of a certificate, and the votes it stands for.
pub proof fn certificates_fixed<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, a: Ctx::Address, i: int)
    ensures
        commit_signers::<Ctx>(x)(a) == exists|i: int| 0 <= i < x.commit_signatures@.len() && (#[trigger] x.commit_signatures@[i]).address == a,
        polka_signers::<Ctx>(z)(a) == exists|i: int| 0 <= i < z.polka_signatures@.len() && (#[trigger] z.polka_signatures@[i]).address == a,
        x.spec_votes().len() == x.commit_signatures@.len(), z.spec_votes().len() == z.polka_signatures@.len(),
        0 <= i < x.commit_signatures@.len() ==> ({
            let (v, s) = (x.spec_votes()[i], x.commit_signatures@[i]);
            &&& v.message.typ == VoteType::Precommit && v.message.height == x.height && v.message.round == x.round && v.message.value == NilOrVal::Val(x.value_id)
            &&& v.message.validator_address == s.address && v.message.extension == s.extension && v.signature == s.signature
        }),
        0 <= i < z.polka_signatures@.len() ==> ({
            let (v, s) = (z.spec_votes()[i], z.polka_signatures@[i]);
            &&& v.message.typ == VoteType::Prevote && v.message.height == z.height && v.message.round == z.round && v.message.value == NilOrVal::Val(z.value_id)
            &&& v.message.validator_address == s.address && v.message.extension is None && v.signature == s.signature
        }),
{
}

/// What the host must see to, input by input.
pub proof fn host_fixed<Ctx: Context>(d: Driver<Ctx>, h: Ctx::Height, r: Round, who: Ctx::Address, value: Ctx::Value, p: SignedProposal<Ctx>, ok: Validity, v: SignedVote<Ctx>,
    x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, to: Timeout, q: Proposal<Ctx>)
    ensures ({
        let c = d.me();
        let s = d.st();
        let room = rv(d.round_state.round) < 0xffff_ffff;
        &&& host_ok::<Ctx>(d, Input::NewRound(h, r, who)) == (room && h == c.height && (member(c.vals, who) ==> s.step == n::Step::Unstarted && r == Round::Some(s.round as u32) && rv(r) == s.round && who == (c.proposer)(s.round)))
        &&& host_ok::<Ctx>(d, Input::ProposeValue(r, value)) == (room && (s.step == n::Step::Propose && rv(r) == s.round ==> s.asked))
        &&& host_ok::<Ctx>(d, Input::Proposal(p, ok)) == (room && (p.message.height == c.height ==> p.message.round is Some && p.message.validator_address == (c.proposer)(rv(p.message.round))))
        &&& host_ok::<Ctx>(d, Input::Vote(v)) == (room && (v.message.height == c.height ==> v.message.round is Some))
        &&& host_ok::<Ctx>(d, Input::CommitCertificate(x)) == (room && (x.height == c.height ==> x.round is Some && 3 * power(c.vals, commit_signers::<Ctx>(x)) > 2 * total(c.vals)))
        &&& host_ok::<Ctx>(d, Input::PolkaCertificate(z)) == (room && (z.height == c.height ==> z.round is Some && 3 * power(c.vals, polka_signers::<Ctx>(z)) > 2 * total(c.vals)))
        &&& host_ok::<Ctx>(d, Input::TimeoutElapsed(to)) == room
        &&& host_ok::<Ctx>(d, Input::SyncDecision(q)) == (room && q.height == c.height)
    }),
{
}

/// The order in which a host's inputs all count.
pub proof fn order_fixed<Ctx: Context>(d: Driver<Ctx>, m: Input<Ctx>)
    ensures
        in_order::<Ctx>(d, m) == (match m { Input::NewRound(_, _, p) => member(d.me().vals, p), _ => d.proposer is Some }),
        d.live() == (d.proposer is Some && member(powers(d.validator_set.vals()), d.proposer->Some_0)),
{
}

/// The run's premises: who plays whom, what a call takes in and hands out, and P1 to P3.
pub proof fn premises_fixed<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, i: int, c: Me<Sh<Ctx>>, k: Call<Ctx>, m: Input<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>, q: Msg<Sh<Ctx>>, now: int)
    ensures
        0 <= i < ms.len() ==> plays::<Ctx>(y, i, ms[i]) == (ms[i].ok() && ms[i].driver.me() == (Me::<Sh<Ctx>> { addr: y.procs[i], height: y.height, vals: y.vals, proposer: y.proposer })),
        eligible::<Ctx>(c, m) == (match m {
            Input::Vote(v) => v.message.height == c.height && member(c.vals, v.message.validator_address),
            Input::Proposal(p, _) => p.message.height == c.height,
            Input::CommitCertificate(x) => x.height == c.height,
            Input::PolkaCertificate(x) => x.height == c.height,
            _ => false,
        }),
        took::<Ctx>(c, Call::Process(m, r)) == (if eligible::<Ctx>(c, m) { messages::<Ctx>(m) } else { Seq::empty() }),
        !(k is Process) ==> took::<Ctx>(c, k).len() == 0 && outputs_of::<Ctx>(k).len() == 0,
        outputs_of::<Ctx>(Call::Process(m, r)) == (match r { Ok(v) => v@, Err(_) => Seq::empty() }),
        gives::<Ctx>(k, q) == exists|u: int| 0 <= u < outputs_of::<Ctx>(k).len() && lower::<Ctx>(#[trigger] outputs_of::<Ctx>(k)[u]) == Out::<Sh<Ctx>>::Net(q),
        one_at_a_time::<Ctx>(ms, ts, te) == {
            &&& ts.len() == ms.len() && te.len() == ms.len()
            &&& forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ts[i]).len() == ms[i].run@.calls.len() && te[i].len() == ms[i].run@.calls.len()
            &&& forall|i: int, x: int| 0 <= i < ms.len() && 0 <= x < ts[i].len() ==> #[trigger] ts[i][x] <= te[i][x]
            &&& forall|i: int, x: int, z: int| 0 <= i < ms.len() && 0 <= x && z == x + 1 && z < ts[i].len() ==> #[trigger] te[i][x] <= #[trigger] ts[i][z]
        },
        sent_before::<Ctx>(ms, te, q, now) == exists|j: int, c: int| 0 <= j < ms.len() && 0 <= c < ms[j].run@.calls.len() && #[trigger] gives::<Ctx>(ms[j].run@.calls[c], q) && te[j][c] < now,
        delivered::<Ctx>(y, ms, ts, te) == forall|i: int, x: int, q: int| 0 <= i < ms.len() && 0 <= x < ms[i].run@.calls.len() && 0 <= q < took_at::<Ctx>(ms[i], x).len() ==>
            !y.procs.contains((#[trigger] took_at::<Ctx>(ms[i], x)[q]).from()) || sent_before::<Ctx>(ms, te, took_at::<Ctx>(ms[i], x)[q], ts[i][x]),
{
    assert forall|a: Ctx::Address| #[trigger] faulty::<Sh<Ctx>>(y)(a) == !y.procs.contains(a) by {}
}

pub proof fn run_fixed<Ctx: Context>(r: Run<Ctx>)
    ensures r.ok() == {
        &&& r.at.len() == r.calls.len() + 1
        &&& exists|h: Ctx::Height, vs: Ctx::ValidatorSet, a: Ctx::Address, p: spec_fn(int) -> Ctx::Address| #[trigger] begun::<Ctx>(r.at[0], h, vs, a, p)
        &&& forall|x: int| 0 <= x < r.calls.len() ==> did::<Ctx>(r.at[x], #[trigger] r.calls[x], r.at[x + 1])
    },
{
}

/// The machine: a height's beginning, its calls, and what its two records hold.
pub proof fn machine_fixed<Ctx: Context>(m: Machine<Ctx>, ks: Seq<Call<Ctx>>, k: Call<Ctx>, x: int)
    ensures
        m.ok() == {
            let r = m.run@;
            &&& r.at.len() == r.calls.len() + 1
            &&& exists|h: Ctx::Height, vs: Ctx::ValidatorSet, a: Ctx::Address, p: spec_fn(int) -> Ctx::Address| #[trigger] begun::<Ctx>(r.at[0], h, vs, a, p)
            &&& forall|x: int| 0 <= x < r.calls.len() ==> did::<Ctx>(r.at[x], #[trigger] r.calls[x], r.at[x + 1])
            &&& r.at.last() == m.driver && m.given@@ == inputs::<Ctx>(r.calls) && m.gave@@ == outputs::<Ctx>(r.calls)
        },
        inputs::<Ctx>(Seq::empty()).len() == 0, outputs::<Ctx>(Seq::empty()).len() == 0,
        inputs::<Ctx>(ks.push(k)) == inputs::<Ctx>(ks) + (match k { Call::Process(m, _) => seq![m], _ => Seq::empty() }),
        outputs::<Ctx>(ks.push(k)) == outputs::<Ctx>(ks) + (match k { Call::Process(_, Ok(v)) => v@, _ => Seq::empty() }),
        took_at::<Ctx>(m, x) == took::<Ctx>(m.run@.at[0].me(), m.run@.calls[x]),
{
    assert(ks.push(k).drop_last() =~= ks);
}

pub proof fn did_fixed<Ctx: Context>(a: Driver<Ctx>, b: Driver<Ctx>, m: Input<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>, v: SignedVote<Ctx>, e: Option<DoubleVote<Ctx>>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>,
    kept: bool, ve: VoteEvidenceMap<Ctx>, pe: EvidenceMap<Ctx>)
    ensures ({
        let ok = a.wf() && b.wf();
        &&& did::<Ctx>(a, Call::Process(m, r), b) == (ok && host_ok::<Ctx>(a, m) && processed::<Ctx>(a, m, b, r))
        &&& did::<Ctx>(a, Call::CompareVote(v, e), b) == (ok && vote_compared::<Ctx>(a, v, b, e))
        &&& did::<Ctx>(a, Call::RecordProposals(x, y, kept), b) == (ok && proposals_recorded::<Ctx>(a, x, y, b, kept))
        &&& did::<Ctx>(a, Call::TakeVoteEvidence(ve), b) == (ok && vote_evidence_taken::<Ctx>(a, b, ve))
        &&& did::<Ctx>(a, Call::TakeProposalEvidence(pe), b) == (ok && proposal_evidence_taken::<Ctx>(a, b, pe))
    }),
{
}

// ---------------------------------------------------------------
// The claims
// ---------------------------------------------------------------

/// Everything that was sent, and what is said of the outputs and the decisions.
pub proof fn claims_fixed<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, m: Machine<Ctx>, q: Msg<Sh<Ctx>>, net: ISet<Msg<Sh<Ctx>>>)
    ensures
        gave_out::<Ctx>(m, q) == exists|u: int| 0 <= u < m.gave@@.len() && lower::<Ctx>(#[trigger] m.gave@@[u]) == Out::<Sh<Ctx>>::Net(q),
        took_in::<Ctx>(m, q) == exists|x: int| 0 <= x < m.run@.calls.len() && (#[trigger] took_at::<Ctx>(m, x)).contains(q),
        network::<Ctx>(y, ms).contains(q) == ((exists|i: int| 0 <= i < ms.len() && gave_out::<Ctx>(#[trigger] ms[i], q))
            || (!y.procs.contains(q.from()) && exists|i: int| 0 <= i < ms.len() && took_in::<Ctx>(#[trigger] ms[i], q))),
        announced::<Ctx>(m) == forall|u: int| 0 <= u < m.gave@@.len() ==> (#[trigger] m.gave@@[u] matches Output::Decide(r, p) ==>
            (m.driver.round_state.decision matches Some(d) && d.value == p.value && d.round == p.round)),
        agree::<Ctx>(ms) == {
            &&& forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len()
                    && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
                    ==> ms[i].driver.round_state.decision->Some_0.value.spec_id() == ms[j].driver.round_state.decision->Some_0.value.spec_id()
            &&& forall|i: int| 0 <= i < ms.len() ==> announced::<Ctx>(#[trigger] ms[i])
        },
{
}

/// Votes: one of each kind in a round, a precommit on a polka, a decision on a quorum of precommits, and the lock.
pub proof fn votes_fixed<Ctx: Context>(y: Sys<Sh<Ctx>>, net: ISet<Msg<Sh<Ctx>>>, m: Machine<Ctx>)
    ensures
        votes_once::<Ctx>(m) == forall|u: int, v: int| 0 <= u < m.gave@@.len() && 0 <= v < m.gave@@.len() ==>
            (#[trigger] m.gave@@[u] matches Output::Vote(a) ==> (#[trigger] m.gave@@[v] matches Output::Vote(b) ==> (a.typ == b.typ && a.round == b.round ==> a == b))),
        on_quorums::<Ctx>(y, net, m) == {
            &&& forall|u: int| 0 <= u < m.gave@@.len() ==> (#[trigger] m.gave@@[u] matches Output::Vote(a) ==>
                    (a.typ == VoteType::Precommit ==> (a.value matches NilOrVal::Val(x) ==> polka::<Sh<Ctx>>(y, net, rv(a.round), x))))
            &&& m.driver.round_state.decision matches Some(d) ==> commits::<Sh<Ctx>>(y, net, rv(d.round), d.value.spec_id())
        },
        obeys_lock::<Ctx>(y, net, m) == forall|u: int, v: int| 0 <= u < m.gave@@.len() && 0 <= v < m.gave@@.len() ==>
            (#[trigger] m.gave@@[u] matches Output::Vote(a) ==> (#[trigger] m.gave@@[v] matches Output::Vote(b) ==>
                (a.typ == VoteType::Precommit && b.typ == VoteType::Prevote && rv(a.round) < rv(b.round) ==>
                    (a.value matches NilOrVal::Val(x) ==> (b.value matches NilOrVal::Val(z) ==>
                        (x != z ==> polka_in::<Sh<Ctx>>(y, net, rv(a.round), rv(b.round), z))))))),
{
}

/// Nothing is lost between two calls, however many are between them.
pub proof fn memory_fixed<Ctx: Context>(m: Machine<Ctx>)
    ensures never_loses::<Ctx>(m) == forall|x: int, z: int| 0 <= x <= z < m.run@.at.len() ==> ({
        let (a, b) = ((#[trigger] m.run@.at[x]).round_state, (#[trigger] m.run@.at[z]).round_state);
        &&& a.locked matches Some(l) ==> b.locked is Some && (b.locked == a.locked || rv(l.round) < rv(b.locked->Some_0.round))
        &&& a.valid matches Some(l) ==> (b.valid matches Some(n) && (rv(l.round) < rv(n.round) || (l.round == n.round && l.value.spec_id() == n.value.spec_id())))
        &&& a.decision is Some ==> b.decision == a.decision
    }),
{
}

/// The conditions under which nothing is left undone.
pub proof fn fair_fixed<Ctx: Context>(m: Machine<Ctx>, d: Driver<Ctx>, c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>)
    ensures
        catches_up::<Ctx>(m) == forall|x: int| 0 <= x < m.run@.calls.len() && (#[trigger] m.run@.calls[x]) is Process && m.run@.at[x + 1].live() ==> ({
            let (a, b) = (m.run@.at[x], m.run@.at[x + 1]);
            settled_but::<Ctx>(b.vote_keeper, b.proposal_keeper, b.round_state, ISet::empty(), Some(Past { vk: a.vote_keeper, pk: a.proposal_keeper, rs: a.round_state }))
        }),
        nothing_undone::<Ctx>(d) == (d.orderly@ && d.proposer is Some ==> settled_but::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state, ISet::empty(), None)),
        no_split::<Sh<Ctx>>(c, s) == forall|k: Kind, r: int, a: Option<ValueId<Ctx>>, b: Option<ValueId<Ctx>>|
            #[trigger] n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, k, c.height, r, a) && #[trigger] n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, k, c.height, r, b) ==> a == b,
{
}

/// Nothing left undone: until a decision, no rule of Algorithm 1 applies to what is stored.
pub proof fn undone_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, i: int, id: ValueId<Ctx>)
    requires settled_but::<Ctx>(vk, pk, rs, ISet::empty(), None), rs.step != Step::Commit,
    ensures
        // L49: a proposal, the first for its value and valid, and a quorum of precommits, or a certificate, for the value
        first_for::<Ctx>(pk, r, id) matches Some(x) && x.1 == Validity::Valid ==> !reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(id)) && !certified::<Ctx>(vk, r, id),
        // L55: more than a third of the voting power in a later round
        rv(r) > rv(rs.round) ==> !one_correct(vk.vals(), seen::<Ctx>(vk.kv(r))),
        // L47: a quorum of precommits, and no timer
        rs.step != Step::Unstarted && reached_any::<Ctx>(vk, rs.round, VoteType::Precommit) ==> timers_v(rs.scheduled_timeouts).contains(Clock::Precommit),
        // L34: a quorum of prevotes, and no timer, unless there is one for a value whose first proposal names a polka of this same round
        rs.step == Step::Prevote && reached_any::<Ctx>(vk, rs.round, VoteType::Prevote) && !timers_v(rs.scheduled_timeouts).contains(Clock::Prevote)
            ==> exists|x: ValueId<Ctx>| reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(x)) && (#[trigger] first_for::<Ctx>(pk, rs.round, x) matches Some(y) && y.0.message.pol_round == rs.round),
        // L44: a quorum of prevotes for nil
        rs.step == Step::Prevote ==> !reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Nil),
        // L36: a proposal, the first for its value and valid, and a quorum of prevotes for the value, that is not yet the valid value of
        // this round, unless the proposal names a polka of this same round
        (rs.step == Step::Prevote || rs.step == Step::Precommit) && (first_for::<Ctx>(pk, rs.round, id) matches Some(x) && x.1 == Validity::Valid && x.0.message.pol_round != rs.round)
            && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(id))
            ==> rs.step == Step::Precommit && (rs.valid matches Some(v) && v.round == rs.round && v.value.spec_id() == id),
        // L22: a proposal for a fresh value
        rs.step == Step::Propose && 0 <= i < pk.props(rs.round).len() ==> pk.props(rs.round)[i].0.message.pol_round != Round::Nil,
        // L28: a proposal, the first for its value, with a quorum of prevotes in the earlier round it names
        rs.step == Step::Propose && 0 <= i < pk.props(rs.round).len() && first_for::<Ctx>(pk, rs.round, pid::<Ctx>(pk.props(rs.round)[i].0.message)) == Some(pk.props(rs.round)[i]) ==> ({
            let p = pk.props(rs.round)[i].0.message;
            !(0 <= rv(p.pol_round) < rv(rs.round) && reached::<Ctx>(vk, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))))
        }),
{
    reveal(settled_but);
    let l = ISet::<Due<Ctx>>::empty();
    if valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id) { assert(w_decide::<Ctx>(l)); }
    if lacks_valid::<Ctx>(vk, pk, rs, id) { assert(w_valid::<Ctx>(l, rs.round, id)); }
    if astray::<Ctx>(vk, pk, rs.round) {
        let x = choose|x: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, rs.round, x) && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(x));
        assert(first_for::<Ctx>(pk, rs.round, x) is Some);
    }
    if rv(r) > rv(rs.round) && one_correct(vk.vals(), seen::<Ctx>(vk.kv(r))) { assert(busy::<Ctx>(vk, r)); assert(w_skip::<Ctx>(l, r)); }
    if 0 <= i < pk.props(rs.round).len() {
        let x = pk.props(rs.round)[i];
        if lacks_prevote::<Ctx>(vk, pk, rs, x) { assert(w_prevote::<Ctx>(rs, l)); }
    }
}

/// A call leaves undone only what was undone before it. `vk`, `pk`, `rs`: what the driver held and where it stood before the call;
/// `vk1`, `pk1`, `rs1`: after it. Until a decision, a rule of Algorithm 1 that applies to what is stored now applied before too. A rule that asks for a
/// step of the present round (L22, L28, L34, L44, L47) applied to a process at this step of this round; the lock (L36) and a decision on a value of this
/// round (L49), to a process in this round, started. Two rules ask for neither, and only what was stored counts: L49 for a value of another round, and
/// L55, which is about later rounds.
pub proof fn left_fixed<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, vk1: VoteKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, rs1: RoundState<Ctx>,
    r: Round, id: ValueId<Ctx>, x: (SignedProposal<Ctx>, Validity))
    requires vk.wf(), settled_but::<Ctx>(vk1, pk1, rs1, ISet::empty(), Some(Past { vk, pk, rs })), rs1.step != Step::Commit,
    ensures ({
        let g = rs1.round;
        let still = rs.round == rs1.round && rs.step == rs1.step;
        let valid = |pk: ProposalKeeper<Ctx>, r: Round| first_for::<Ctx>(pk, r, id) is Some && first_for::<Ctx>(pk, r, id)->Some_0.1 == Validity::Valid;
        let two = |vk: VoteKeeper<Ctx>, r: Round, k: VoteType, y: NilOrVal<ValueId<Ctx>>| quorum(vk.vals(), casts::<Ctx>(vk.kv(r), k, y));
        let any = |vk: VoteKeeper<Ctx>, k: VoteType| quorum(vk.vals(), voted::<Ctx>(vk.kv(g), k));
        let timer = |rs: RoundState<Ctx>, k: Clock| timers_v(rs.scheduled_timeouts).contains(k);
        // the value is valid and of this round's lock already
        let kept = |rs: RoundState<Ctx>| rs.valid matches Some(v) && v.round == rs.round && v.value.spec_id() == id;
        let votable = |vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>| {
            let p = x.0.message;
            &&& pk.props(g).contains(x)
            &&& p.pol_round == Round::Nil || (0 <= rv(p.pol_round) < rv(g) && two(vk, p.pol_round, VoteType::Prevote, NilOrVal::Val(p.value.spec_id())) && first_for::<Ctx>(pk, g, p.value.spec_id()) == Some(x))
        };
        // L49; a round that starts with a decision at hand is decided
        &&& valid(pk1, r) && (two(vk1, r, VoteType::Precommit, NilOrVal::Val(id)) || certified::<Ctx>(vk1, r, id))
                ==> valid(pk, r) && (two(vk, r, VoteType::Precommit, NilOrVal::Val(id)) || certified::<Ctx>(vk, r, id))
                    && (r == g && rs1.step != Step::Unstarted ==> rs.round == g && rs.step != Step::Unstarted)
        // L55
        &&& rv(r) > rv(g) && one_correct(vk1.vals(), seen::<Ctx>(vk1.kv(r))) ==> one_correct(vk.vals(), seen::<Ctx>(vk.kv(r)))
        // L47
        &&& rs1.step != Step::Unstarted && any(vk1, VoteType::Precommit) && !timer(rs1, Clock::Precommit) ==> still && any(vk, VoteType::Precommit) && !timer(rs, Clock::Precommit)
        // L34, but for a polka for a value whose first proposal names a polka of this same round
        &&& rs1.step == Step::Prevote && any(vk1, VoteType::Prevote) && !timer(rs1, Clock::Prevote) ==> still && ((any(vk, VoteType::Prevote) && !timer(rs, Clock::Prevote))
                || exists|y: ValueId<Ctx>| two(vk1, g, VoteType::Prevote, NilOrVal::Val(y)) && (#[trigger] first_for::<Ctx>(pk1, g, y) matches Some(w) && w.0.message.pol_round == g))
        // L44
        &&& rs1.step == Step::Prevote && two(vk1, g, VoteType::Prevote, NilOrVal::Nil) ==> still && two(vk, g, VoteType::Prevote, NilOrVal::Nil)
        // L36, but for such a value; what was undone at the prevote step may be at the precommit step
        &&& (rs1.step == Step::Prevote || (rs1.step == Step::Precommit && !kept(rs1))) && valid(pk1, g) && first_for::<Ctx>(pk1, g, id)->Some_0.0.message.pol_round != g && two(vk1, g, VoteType::Prevote, NilOrVal::Val(id))
                ==> rs.round == g && (rs.step == Step::Prevote || (rs.step == Step::Precommit && !kept(rs))) && valid(pk, g) && two(vk, g, VoteType::Prevote, NilOrVal::Val(id))
        // L22, L28
        &&& rs1.step == Step::Propose && votable(vk1, pk1) ==> still && votable(vk, pk)
    }),
{
    reveal(settled_but);
    let l = ISet::<Due<Ctx>>::empty();
    let p = Past::<Ctx> { vk, pk, rs };
    let started = r == rs1.round && rs1.step != Step::Unstarted ==> p.in_round(rs1);
    if valid_first::<Ctx>(pk1, r, id) && decidable::<Ctx>(vk1, r, id) && !(valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id) && started) { assert(w_decide::<Ctx>(l)); }
    if rv(r) > rv(rs1.round) && one_correct(vk1.vals(), seen::<Ctx>(vk1.kv(r))) {
        assert(busy::<Ctx>(vk1, r));
        assert(busy::<Ctx>(vk, r) || w_skip::<Ctx>(l, r));
        lemma_busy::<Ctx>(vk, r);
    }
    if lacks_valid::<Ctx>(vk1, pk1, rs1, id) && !lacks_valid::<Ctx>(vk, pk, rs, id) { assert(w_valid::<Ctx>(l, rs1.round, id)); }
    if lacks_prevote::<Ctx>(vk1, pk1, rs1, x) && !(p.still(rs1) && lacks_prevote::<Ctx>(vk, pk, rs, x)) { assert(w_prevote::<Ctx>(rs1, l)); }
    if astray::<Ctx>(vk1, pk1, rs1.round) {
        let y = choose|y: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk1, rs1.round, y) && reached::<Ctx>(vk1, rs1.round, VoteType::Prevote, NilOrVal::Val(y));
        assert(first_for::<Ctx>(pk1, rs1.round, y) is Some);
    }
    assert(lacks_precommit_timer::<Ctx>(vk1, rs1) ==> p.still(rs1) && lacks_precommit_timer::<Ctx>(vk, rs));
    assert(lacks_prevote_timer::<Ctx>(vk1, rs1) ==> p.still(rs1) && (astray::<Ctx>(vk1, pk1, rs1.round) || lacks_prevote_timer::<Ctx>(vk, rs)));
    assert(lacks_nil::<Ctx>(vk1, rs1) ==> p.still(rs1) && lacks_nil::<Ctx>(vk, rs));
    assert(lacks_valid::<Ctx>(vk1, pk1, rs1, id) ==> rs.round == rs1.round && lacks_valid::<Ctx>(vk, pk, rs, id));
    assert(lacks_prevote::<Ctx>(vk1, pk1, rs1, x) ==> p.still(rs1) && lacks_prevote::<Ctx>(vk, pk, rs, x));
    assert(valid_first::<Ctx>(pk1, r, id) && decidable::<Ctx>(vk1, r, id) ==> valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id) && started);
}

/// A round of which the keeper has spoken has votes of more than a third of the voting power.
proof fn lemma_busy<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round)
    requires vk.wf(), busy::<Ctx>(vk, r),
    ensures one_correct(vk.vals(), seen::<Ctx>(vk.kv(r))),
{
    let (vals, kv) = (vk.vals(), vk.kv(r));
    if !skips::<Ctx>(vals, kv) {
        let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk.said(r, o);
        assert(backed::<Ctx>(vals, kv, r, o));
        lemma_power_mono(vals, voted::<Ctx>(kv, VoteType::Prevote), seen::<Ctx>(kv));
        lemma_power_mono(vals, voted::<Ctx>(kv, VoteType::Precommit), seen::<Ctx>(kv));
    }
}

// ---------------------------------------------------------------
// One call of `process`
// ---------------------------------------------------------------

/// The driver's own invariant says, between two calls, that every field is what the log says.
pub proof fn driver_fixed<Ctx: Context>(d: Driver<Ctx>)
    requires d.wf(),
    ensures ({
        let c = d.me();
        let s = d.st();
        &&& log_ok::<Sh<Ctx>>(d.log@, c) && s == state_of::<Sh<Ctx>>(d.log@) && d.log@.consts() == Who::Correct(c)
        &&& d.handed() == outs::<Sh<Ctx>>(d.log@@) && d.heard() == ins::<Sh<Ctx>>(d.log@@) && d.followed() == rules::<Sh<Ctx>>(d.log@@)
        &&& c.addr == d.address && c.height == d.round_state.height && c.vals == powers(d.validator_set.vals()) && d.vote_keeper.validator_set == d.validator_set
        // the state the theorem speaks of is read off the driver's own fields, but for what the code keeps less of
        &&& d.state() == s && d.state() == (Node::<Sh<Ctx>> {
                round: s.round, asked: s.asked, votes: s.votes, props: s.props, step: stepv(d.round_state.step), locked: at_v::<Ctx>(d.round_state.locked),
                valid: at_v::<Ctx>(d.round_state.valid), decision: at_v::<Ctx>(d.round_state.decision), timers: timers_v(d.round_state.scheduled_timeouts) })
        &&& standard(d.threshold_params) && standard(d.vote_keeper.threshold_params) && same::<Ctx>(d.round_state, s)
        &&& d.live() ==> d.round_state.round != Round::Nil && rv(d.round_state.round) == s.round
        &&& d.proposer is None ==> d.round_state.round == Round::Nil && d.round_state.step == Step::Unstarted && s.round == 0
        // what the keepers hold was received
        &&& forall|r: Round, i: int| 0 <= i < d.vote_keeper.kv(r).len() ==> s.votes.contains(vote_v::<Ctx>((#[trigger] d.vote_keeper.kv(r)[i]).message))
        &&& forall|r: Round, i: int| 0 <= i < d.proposal_keeper.props(r).len() ==> s.props.contains((prop_v::<Ctx>((#[trigger] d.proposal_keeper.props(r)[i]).0.message), d.proposal_keeper.props(r)[i].1 == Validity::Valid))
        // the certificate held justifies its round
        &&& d.round_certificate matches Some(e) ==> justifies::<Ctx>(c, s, e)
        // nothing waits
        &&& d.pending_inputs@.len() == 0
        &&& d.orderly@ && d.proposer is Some && no_split::<Sh<Ctx>>(c, s) ==> settled_but::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state, ISet::empty(), None)
    }),
{
    let c = d.me();
    let s = d.st();
    assert forall|r: Round, i: int| 0 <= i < d.proposal_keeper.props(r).len() implies s.props.contains((prop_v::<Ctx>((#[trigger] d.proposal_keeper.props(r)[i]).0.message), d.proposal_keeper.props(r)[i].1 == Validity::Valid)) by {
        let x = d.proposal_keeper.props(r)[i];
        assert(prop_in::<Ctx>(c, s, x.0.message, x.1 == Validity::Valid));
    }
}

/// A round certificate: whose votes it has, and how many it takes.
pub proof fn justifies_fixed<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, e: EnterRoundCertificate<Ctx>, a: Ctx::Address)
    ensures
        round_signers::<Ctx>(e.certificate)(a) == exists|i: int| 0 <= i < e.certificate.round_signatures@.len() && (#[trigger] e.certificate.round_signatures@[i]).address == a,
        justifies::<Ctx>(c, s, e) == ({
            let x = e.certificate;
            &&& x.height == c.height
            &&& forall|i: int| 0 <= i < x.round_signatures@.len() ==> {
                let g = #[trigger] x.round_signatures@[i];
                &&& s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(g.vote_type), c.height, rv(x.round), idv(g.value_id), g.address))
                &&& x.cert_type == RoundCertificateType::Precommit ==> g.vote_type == VoteType::Precommit
            }
            &&& if x.cert_type == RoundCertificateType::Skip { e.enter_round == x.round && 3 * power(c.vals, round_signers::<Ctx>(x)) > total(c.vals) }
                else { rv(e.enter_round) == rv(x.round) + 1 && 3 * power(c.vals, round_signers::<Ctx>(x)) > 2 * total(c.vals) }
        }),
{
}

/// When an input is refused, and why.
pub proof fn refusal_fixed<Ctx: Context>(d: Driver<Ctx>, h: Ctx::Height, r: Round, who: Ctx::Address, value: Ctx::Value, p: SignedProposal<Ctx>, ok: Validity, v: SignedVote<Ctx>,
    x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, to: Timeout, q: Proposal<Ctx>)
    ensures ({
        let g = d.round_state.height;
        &&& refusal::<Ctx>(d, Input::NewRound(h, r, who)) is None && refusal::<Ctx>(d, Input::ProposeValue(r, value)) is None && refusal::<Ctx>(d, Input::TimeoutElapsed(to)) is None
        &&& refusal::<Ctx>(d, Input::Proposal(p, ok)) == (if p.message.height == g { None } else { Some(Error::InvalidProposalHeight { proposal_height: p.message.height, consensus_height: g }) })
        &&& refusal::<Ctx>(d, Input::Vote(v)) == (if v.message.height != g { Some(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: g }) }
                else if member(d.me().vals, v.message.validator_address) { None } else { Some(Error::ValidatorNotFound(v.message.validator_address)) })
        &&& refusal::<Ctx>(d, Input::CommitCertificate(x)) == (if x.height == g { None } else { Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: g }) })
        &&& refusal::<Ctx>(d, Input::PolkaCertificate(z)) == (if z.height == g { None } else { Some(Error::InvalidCertificateHeight { certificate_height: z.height, consensus_height: g }) })
        &&& refusal::<Ctx>(d, Input::SyncDecision(q)) == (if certified::<Ctx>(d.vote_keeper, q.round, q.value.spec_id()) { None } else { Some(Error::CertificateNotFound { round: q.round, value_id: q.value.spec_id() }) })
        &&& no_proposer::<Ctx>(d) == (match d.proposer { None => Error::NoProposer(g, d.round_state.round), Some(p) => Error::ProposerNotFound(p) })
    }),
{
}

/// What an input brings, as rules and as messages, and the rule its host asks for with it.
pub proof fn asked_fixed<Ctx: Context>(d: Driver<Ctx>, h: Ctx::Height, r: Round, who: Ctx::Address, value: Ctx::Value, p: SignedProposal<Ctx>, ok: Validity, v: SignedVote<Ctx>,
    x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, to: Timeout, q: Proposal<Ctx>, i: int, vs: Seq<SignedVote<Ctx>>)
    ensures ({
        let rs = d.round_state;
        let here = d.live() && r == rs.round;
        &&& receives::<Ctx>(vs).len() == vs.len() && (0 <= i < vs.len() ==> receives::<Ctx>(vs)[i] == Label::<Sh<Ctx>>::ReceiveVote(vote_v::<Ctx>(vs[i].message)))
        &&& received::<Ctx>(Input::Proposal(p, ok)) == seq![Label::<Sh<Ctx>>::ReceiveProp(prop_v::<Ctx>(p.message), ok == Validity::Valid)]
        &&& received::<Ctx>(Input::Vote(v)) == receives::<Ctx>(seq![v])
        &&& received::<Ctx>(Input::CommitCertificate(x)) == receives::<Ctx>(x.spec_votes()) && received::<Ctx>(Input::PolkaCertificate(z)) == receives::<Ctx>(z.spec_votes())
        &&& messages::<Ctx>(Input::Proposal(p, ok)) == seq![Msg::<Sh<Ctx>>::Prop(prop_v::<Ctx>(p.message))]
        &&& messages::<Ctx>(Input::Vote(v)).len() == 1 && messages::<Ctx>(Input::Vote(v))[0] == Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v.message))
        &&& messages::<Ctx>(Input::CommitCertificate(x)).len() == x.spec_votes().len() && messages::<Ctx>(Input::PolkaCertificate(z)).len() == z.spec_votes().len()
        &&& 0 <= i < x.spec_votes().len() ==> messages::<Ctx>(Input::CommitCertificate(x))[i] == Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(x.spec_votes()[i].message))
        &&& 0 <= i < z.spec_votes().len() ==> messages::<Ctx>(Input::PolkaCertificate(z))[i] == Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(z.spec_votes()[i].message))
        &&& received::<Ctx>(Input::NewRound(h, r, who)).len() == 0 && received::<Ctx>(Input::ProposeValue(r, value)).len() == 0
        &&& received::<Ctx>(Input::TimeoutElapsed(to)).len() == 0 && received::<Ctx>(Input::SyncDecision(q)).len() == 0
        &&& messages::<Ctx>(Input::NewRound(h, r, who)).len() == 0 && messages::<Ctx>(Input::ProposeValue(r, value)).len() == 0
        &&& messages::<Ctx>(Input::TimeoutElapsed(to)).len() == 0 && messages::<Ctx>(Input::SyncDecision(q)).len() == 0
        &&& asked_for::<Ctx>(d, Input::NewRound(h, r, who)) == (if member(d.me().vals, who) { seq![Label::<Sh<Ctx>>::StartRound] } else { Seq::empty() })
        &&& asked_for::<Ctx>(d, Input::ProposeValue(r, value)) == (if here && rs.step == Step::Propose { seq![Label::<Sh<Ctx>>::ProposeValue(value)] } else { Seq::empty() })
        &&& asked_for::<Ctx>(d, Input::TimeoutElapsed(Timeout { kind: TimeoutKind::Propose, round: r })) == (if here && rs.step == Step::Propose { seq![Label::<Sh<Ctx>>::TimeoutPropose] } else { Seq::empty() })
        &&& asked_for::<Ctx>(d, Input::TimeoutElapsed(Timeout { kind: TimeoutKind::Prevote, round: r })) == (if here && rs.step == Step::Prevote { seq![Label::<Sh<Ctx>>::TimeoutPrevote] } else { Seq::empty() })
        &&& asked_for::<Ctx>(d, Input::TimeoutElapsed(Timeout { kind: TimeoutKind::Precommit, round: r })) == (if here && rs.step != Step::Commit { seq![Label::<Sh<Ctx>>::TimeoutPrecommit] } else { Seq::empty() })
        &&& (to.kind == TimeoutKind::Rebroadcast || to.kind is FinalizeHeight) ==> asked_for::<Ctx>(d, Input::TimeoutElapsed(to)).len() == 0
        &&& asked_for::<Ctx>(d, Input::SyncDecision(q)) == (if d.live() && rs.step != Step::Commit { seq![Label::<Sh<Ctx>>::DecideFromPeer(prop_v::<Ctx>(q))] } else { Seq::empty() })
        &&& asked_for::<Ctx>(d, Input::Proposal(p, ok)).len() == 0 && asked_for::<Ctx>(d, Input::Vote(v)).len() == 0
        &&& asked_for::<Ctx>(d, Input::CommitCertificate(x)).len() == 0 && asked_for::<Ctx>(d, Input::PolkaCertificate(z)).len() == 0
    }),
{
}

/// Which rules the driver may follow without being asked.
pub proof fn evidence_fixed<D: Dom>(l: Label<D>)
    ensures by_evidence::<D>(l) == !(l is StartRound || l is ProposeValue || l is ReceiveVote || l is ReceiveProp || l is TimeoutPropose || l is TimeoutPrevote || l is TimeoutPrecommit || l is DecideFromPeer),
{
}

/// One call, in full: refused, or taken in, with everything it did and returned.
pub proof fn processed_fixed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    ensures
        processed::<Ctx>(d0, m, d1, r) == match refusal::<Ctx>(d0, m) {
            Some(e) => r == Err::<Vec<Output<Ctx>>, Error<Ctx>>(e) && d1 == d0,
            None => {
                &&& position::<Ctx>(d1.round_state) == target::<Ctx>(d0, m, d1)
                &&& stays::<Ctx>(d0, d1) && kept::<Ctx>(d0, m, d1)
                &&& d1.proposer == (match m { Input::NewRound(_, _, p) => Some(p), _ => d0.proposer })
                &&& d1.orderly@ == (d0.orderly@ && in_order::<Ctx>(d0, m))
                &&& exists|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, d1, more)
                &&& stamped::<Ctx>(d0, m, d1) && prompt::<Ctx>(d0, m, d1)
                &&& match r {
                    Ok(v) => remembers::<Ctx>(d0, v@, d1) && exists|xs: Seq<Out<Sh<Ctx>>>| d1.handed() == d0.handed() + xs && #[trigger] exactly::<Ctx>(d0.round_state.height, v@, xs),
                    Err(e) => e == no_proposer::<Ctx>(d1) && d1.last_prevote == d0.last_prevote && d1.last_precommit == d0.last_precommit,
                }
                // it fails exactly when the state machine has something to do and the round has no proposer among the validators
                &&& r is Err == (amounts_to::<Ctx>(d0, m) is Some && !(d1.proposer is Some && member(powers(d1.validator_set.vals()), d1.proposer->Some_0)))
                // without that proposer, nothing but the messages is recorded, whether the call fails or not
                &&& !(d1.proposer is Some && member(powers(d1.validator_set.vals()), d1.proposer->Some_0)) ==> {
                        &&& d1.round_state == (match m { Input::NewRound(_, q, _) => RoundState::<Ctx> { round: q, ..d0.round_state }, _ => d0.round_state })
                        &&& d1.handed() == d0.handed() && d1.followed() == d0.followed() + received::<Ctx>(m)
                    }
            },
        },
{
}

/// What each input is to the state machine, by the table at the top of driver/mux.rs.
pub proof fn amounts_fixed<Ctx: Context>(d: Driver<Ctx>, h: Ctx::Height, r: Round, who: Ctx::Address, value: Ctx::Value, p: SignedProposal<Ctx>, ok: Validity, v: SignedVote<Ctx>,
    x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, q: Proposal<Ctx>, k: TimeoutKind)
    ensures ({
        let (vk, pk, rs) = (d.vote_keeper, d.proposal_keeper, d.round_state);
        let two = |r: Round, k: VoteType, id: ValueId<Ctx>| quorum(vk.vals(), casts::<Ctx>(vk.kv(r), k, NilOrVal::Val(id)));
        let of = |m: Input<Ctx>| amounts_to::<Ctx>(d, m);
        &&& of(Input::NewRound(h, r, who)) == Some((r, RoundInput::<Ctx>::NewRound(r))) && of(Input::ProposeValue(r, value)) == Some((r, RoundInput::<Ctx>::ProposeValue(value)))
        &&& of(Input::SyncDecision(q)) == Some((q.round, RoundInput::<Ctx>::ProposalAndPrecommitValue(q)))
        &&& of(Input::TimeoutElapsed(Timeout { kind: k, round: r })) == (match k {
                TimeoutKind::Propose => Some((r, RoundInput::<Ctx>::TimeoutPropose)), TimeoutKind::Prevote => Some((r, RoundInput::TimeoutPrevote)), TimeoutKind::Precommit => Some((r, RoundInput::TimeoutPrecommit)),
                TimeoutKind::Rebroadcast | TimeoutKind::FinalizeHeight(_) => None })
        &&& of(Input::Proposal(p, ok)) == ({
                let m = p.message;
                let id = m.value.spec_id();
                let earlier = 0 <= rv(m.pol_round) < rv(rs.round) && two(m.pol_round, VoteType::Prevote, id);
                if rs.round == Round::Nil { None }
                else if ok == Validity::Invalid {
                    if rs.step == Step::Propose && m.pol_round == Round::Nil { Some((m.round, RoundInput::<Ctx>::InvalidProposal)) }
                    else if rs.step == Step::Propose && earlier { Some((m.round, RoundInput::InvalidProposalAndPolkaPrevious(m))) } else { None }
                }
                else if rs.decision is None && (certified::<Ctx>(vk, m.round, id) || two(m.round, VoteType::Precommit, id)) { Some((m.round, RoundInput::ProposalAndPrecommitValue(m))) }
                else if m.round != rs.round { None }
                else if two(m.round, VoteType::Prevote, id) && (rs.step == Step::Prevote || rs.step == Step::Precommit || rs.step == Step::Commit) { Some((m.round, RoundInput::ProposalAndPolkaCurrent(m))) }
                else if rs.step == Step::Propose && earlier { Some((m.round, RoundInput::ProposalAndPolkaPrevious(m))) }
                else if m.pol_round == Round::Nil { Some((m.round, RoundInput::Proposal(m))) } else { None }
            })
        &&& of(Input::Vote(v)) == ({
                let w = v.message.round;
                match answer::<Ctx>(vk, v, rs.round, false) {
                    None => None,
                    Some(VKOutput::PolkaAny) => Some((w, RoundInput::<Ctx>::PolkaAny)),
                    Some(VKOutput::PolkaNil) => Some((w, RoundInput::PolkaNil)),
                    Some(VKOutput::PrecommitAny) => Some((w, RoundInput::PrecommitAny)),
                    Some(VKOutput::SkipRound(q)) => Some((w, RoundInput::SkipRound(q))),
                    Some(VKOutput::PrecommitValue(id)) => match first_for::<Ctx>(pk, w, id) {
                        Some((s, Validity::Valid)) => Some((w, RoundInput::ProposalAndPrecommitValue(s.message))),
                        _ => if rv(w) > rv(rs.round) { Some((w, RoundInput::SkipRound(w))) } else { Some((w, RoundInput::PrecommitAny)) },
                    },
                    Some(VKOutput::PolkaValue(id)) => match first_for::<Ctx>(pk, rs.round, id) {
                        Some((s, y)) => {
                            let m = s.message;
                            if m.pol_round != Round::Nil && m.pol_round == w { Some((m.round, if y == Validity::Valid { RoundInput::ProposalAndPolkaPrevious(m) } else { RoundInput::InvalidProposalAndPolkaPrevious(m) })) }
                            else if m.round == w && y == Validity::Valid { Some((w, RoundInput::ProposalAndPolkaCurrent(m))) } else { Some((w, RoundInput::PolkaAny)) }
                        },
                        None => Some((w, RoundInput::PolkaAny)),
                    },
                }
            })
        &&& of(Input::CommitCertificate(x)) == Some((x.round, match first_for::<Ctx>(pk, x.round, x.value_id) {
                Some((s, Validity::Valid)) => RoundInput::<Ctx>::ProposalAndPrecommitValue(s.message),
                _ => if rv(x.round) > rv(rs.round) { RoundInput::SkipRound(x.round) } else { RoundInput::PrecommitAny } }))
        &&& of(Input::PolkaCertificate(z)) == (if rv(z.round) > rv(rs.round) { Some((z.round, RoundInput::<Ctx>::SkipRound(z.round))) } else {
                match first_for::<Ctx>(pk, rs.round, z.value_id) {
                    None => Some((z.round, RoundInput::PolkaAny)),
                    Some((s, y)) => {
                        let m = s.message;
                        if m.pol_round == z.round { Some((m.round, if y == Validity::Valid { RoundInput::ProposalAndPolkaPrevious(m) } else { RoundInput::InvalidProposalAndPolkaPrevious(m) })) }
                        else if m.round != z.round { None }
                        else if y == Validity::Valid { Some((m.round, RoundInput::ProposalAndPolkaCurrent(m))) } else { Some((z.round, RoundInput::PolkaAny)) }
                    },
                }
            })
    }),
{
    reveal(amounts_to);
}

/// The last votes a driver remembers: none handed out changes nothing, and each one handed out takes its kind's place.
pub proof fn remembers_fixed<Ctx: Context>(d0: Driver<Ctx>, os: Seq<Output<Ctx>>, d1: Driver<Ctx>, last: Option<Vote<Ctx>>, o: Output<Ctx>, k: VoteType)
    ensures
        remembers::<Ctx>(d0, os, d1) == (d1.last_prevote == last_cast::<Ctx>(d0.last_prevote, os, VoteType::Prevote) && d1.last_precommit == last_cast::<Ctx>(d0.last_precommit, os, VoteType::Precommit)),
        last_cast::<Ctx>(last, Seq::empty(), k) == last,
        last_cast::<Ctx>(last, os.push(o), k) == (match o { Output::Vote(v) if v.typ == k => Some(v), _ => last_cast::<Ctx>(last, os, k) }),
{
    assert(os.push(o).drop_last() =~= os);
}

pub proof fn rules_fixed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>, more: Seq<Label<Sh<Ctx>>>, new: Seq<Label<Sh<Ctx>>>)
    ensures
        new_rules::<Ctx>(d0, m, d1, more) == {
            &&& d1.followed() == d0.followed() + received::<Ctx>(m) + asked_for::<Ctx>(d0, m) + more
            &&& forall|i: int| 0 <= i < more.len() ==> by_evidence::<Sh<Ctx>>(#[trigger] more[i])
            &&& d1.heard() == d0.heard() + messages::<Ctx>(m)
            &&& passport::<Ctx>(d0, asked_for::<Ctx>(d0, m) + more, d1)
            // the first of them: `led_fixed`
            &&& led::<Ctx>(d0, m, d1.live(), d1.proposer, asked_for::<Ctx>(d0, m) + more)
        },
        passport::<Ctx>(d0, new, d1) == {
            let r = d0.round_state.round;
            &&& d1.round_certificate == d0.round_certificate || (d1.round_certificate matches Some(e) && rv(e.enter_round) > rv(r))
            &&& forall|q: int| #[trigger] new.contains(Label::<Sh<Ctx>>::SkipTo(q)) ==> (d1.round_certificate matches Some(e) && rv(e.enter_round) == q)
            &&& new.contains(Label::<Sh<Ctx>>::TimeoutPrecommit) && (quorum(d0.vote_keeper.vals(), voted::<Ctx>(d0.vote_keeper.kv(r), VoteType::Precommit)) || d0.vote_keeper.commit_certificates.spec_get(r) is Some)
                ==> (d1.round_certificate matches Some(e) && rv(e.enter_round) == rv(r) + 1)
        },
{
}

/// The first rule that a call follows, but for the messages it stores. `q`, `x`: what the call amounts to (`amounts_fixed`), and so what each line of that
/// table does at once, wherever Algorithm 1 has a rule for it.
pub proof fn led_fixed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, who: Option<Ctx::Address>, rules: Seq<Label<Sh<Ctx>>>, q: Round, x: RoundInput<Ctx>)
    requires led::<Ctx>(d0, m, true, who, rules), amounts_to::<Ctx>(d0, m) == Some((q, x)),
    ensures ({
        let rs = d0.round_state;
        let here = rs.round == q;
        let timer = |k: Clock| timers_v(rs.scheduled_timeouts).contains(k);
        let earlier = |p: Proposal<Ctx>| 0 <= rv(p.pol_round) < rv(rs.round);
        let first = |l: Label<Sh<Ctx>>| rules.len() > 0 && rules[0] == l;
        !(m is NewRound) && rs.step != Step::Commit ==> {
            &&& rs.decision is None ==> (x matches RoundInput::ProposalAndPrecommitValue(p) ==> first(if m is SyncDecision { Label::DecideFromPeer(prop_v::<Ctx>(p)) } else { Label::Decide(prop_v::<Ctx>(p)) }))
            &&& x matches RoundInput::SkipRound(r) ==> (rv(r) > rv(rs.round) ==> first(Label::SkipTo(rv(r))))
            &&& x is PrecommitAny && here && !timer(Clock::Precommit) ==> first(Label::AnyPrecommits)
            &&& here && rs.step == Step::Propose ==> {
                    &&& x matches RoundInput::Proposal(p) ==> (p.pol_round == Round::Nil ==> first(Label::PrevoteFresh(prop_v::<Ctx>(p), true)))
                    &&& x is InvalidProposal ==> rules.len() > 0 && (rules[0] matches Label::PrevoteFresh(_, ok) && !ok)
                    &&& x matches RoundInput::ProposalAndPolkaPrevious(p) ==> (earlier(p) ==> first(Label::PrevoteAgain(prop_v::<Ctx>(p), true)))
                    &&& x matches RoundInput::InvalidProposalAndPolkaPrevious(p) ==> (earlier(p) ==> first(Label::PrevoteAgain(prop_v::<Ctx>(p), false)))
                    &&& x matches RoundInput::ProposeValue(v) ==> (first(Label::ProposeValue(v)))
                    &&& x is TimeoutPropose ==> first(Label::TimeoutPropose)
                }
            &&& here && rs.step == Step::Prevote ==> {
                    &&& x is PolkaAny && !timer(Clock::Prevote) ==> first(Label::AnyPrevotes)
                    &&& x is PolkaNil ==> first(Label::PolkaForNil)
                    &&& x matches RoundInput::ProposalAndPolkaCurrent(p) ==> first(Label::PolkaForValue(prop_v::<Ctx>(p)))
                    &&& x is TimeoutPrevote ==> first(Label::TimeoutPrevote)
                }
            &&& here && rs.step == Step::Precommit ==>
                    (x matches RoundInput::ProposalAndPolkaCurrent(p) ==> (rs.valid != Some(RoundValue { value: p.value, round: rs.round }) ==> first(Label::PolkaForValue(prop_v::<Ctx>(p)))))
            &&& x is TimeoutPrecommit && here ==> first(Label::TimeoutPrecommit)
        }
    }),
{
    reveal(led);
}

/// The round certificate after an input: which inputs replace it, and by what.
pub proof fn stamped_fixed<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, h: Ctx::Height, q: Round, who: Ctx::Address, value: Ctx::Value, p: SignedProposal<Ctx>, ok: Validity, v: SignedVote<Ctx>,
    x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, to: Timeout, y: Proposal<Ctx>)
    ensures ({
        let (c0, c1) = (d0.round_certificate, d1.round_certificate);
        let g = d0.round_state.height;
        let r = d0.round_state.round;
        let next = Round::Some((rv(r) + 1) as u32);
        let any = quorum(d0.vote_keeper.vals(), voted::<Ctx>(d0.vote_keeper.kv(r), VoteType::Precommit));
        &&& stamped::<Ctx>(d0, Input::NewRound(h, q, who), d1) == (c1 == c0) && stamped::<Ctx>(d0, Input::ProposeValue(q, value), d1) == (c1 == c0)
        &&& stamped::<Ctx>(d0, Input::Proposal(p, ok), d1) == (c1 == c0) && stamped::<Ctx>(d0, Input::SyncDecision(y), d1) == (c1 == c0)
        // a vote: the keeper calls for a later round, or it completes two thirds of any precommits
        &&& stamped::<Ctx>(d0, Input::Vote(v), d1) ==> exists|o: Option<VKOutput<ValueId<Ctx>>>| #[trigger] vote_applied::<Ctx>(d0.vote_keeper, d1.vote_keeper, v, r, false, o) && {
                let w = v.message.round;
                if (o matches Some(VKOutput::SkipRound(_))) || ((o matches Some(VKOutput::PrecommitValue(_))) && rv(w) > rv(r)) { of_votes::<Ctx>(c1, g, w, w, RoundCertificateType::Skip, d1.vote_keeper.kv(w)) }
                else if o == Some(VKOutput::<ValueId<Ctx>>::PrecommitAny) && w == r { of_votes::<Ctx>(c1, g, after(r), r, RoundCertificateType::Precommit, d1.vote_keeper.kv(r)) }
                else { c1 == c0 }
            }
        // a certificate for a later round
        &&& stamped::<Ctx>(d0, Input::CommitCertificate(x), d1) == (if rv(x.round) > rv(r) { from_commit::<Ctx>(c1, x, RoundCertificateType::Skip, x.round) } else { c1 == c0 })
        &&& stamped::<Ctx>(d0, Input::PolkaCertificate(z), d1) == (if rv(z.round) > rv(r) { from_polka::<Ctx>(c1, z) } else { c1 == c0 })
        // the precommit timer, when it ends the round
        &&& stamped::<Ctx>(d0, Input::TimeoutElapsed(to), d1) == ({
                let ends = to.kind == TimeoutKind::Precommit && to.round == r && d0.live() && d0.round_state.step != Step::Commit;
                let there = c0 is Some && c0->Some_0.enter_round == after(r);
                let certificate = d0.vote_keeper.commit_certificates.spec_get(r);
                if ends && !there && any { of_votes::<Ctx>(c1, g, after(r), r, RoundCertificateType::Precommit, d0.vote_keeper.kv(r)) }
                else if ends && !there && certificate is Some { from_commit::<Ctx>(c1, certificate->Some_0, RoundCertificateType::Precommit, after(r)) }
                else { c1 == c0 }
            })
        &&& 0 <= rv(r) < 0xffff_ffff ==> after(r) == next
    }),
{
    let (c0, c1) = (d0.round_certificate, d1.round_certificate);
    let g = d0.round_state.height;
    let r = d0.round_state.round;
    let w = v.message.round;
    let f = |o: Option<VKOutput<ValueId<Ctx>>>| {
        if (o matches Some(VKOutput::SkipRound(_))) || ((o matches Some(VKOutput::PrecommitValue(_))) && rv(w) > rv(r)) { of_votes::<Ctx>(c1, g, w, w, RoundCertificateType::Skip, d1.vote_keeper.kv(w)) }
        else if o == Some(VKOutput::<ValueId<Ctx>>::PrecommitAny) && w == r { of_votes::<Ctx>(c1, g, after(r), r, RoundCertificateType::Precommit, d1.vote_keeper.kv(r)) }
        else { c1 == c0 }
    };
    if stamped::<Ctx>(d0, Input::Vote(v), d1) {
        let o = choose|o: Option<VKOutput<ValueId<Ctx>>>| #[trigger] vote_applied::<Ctx>(d0.vote_keeper, d1.vote_keeper, v, r, false, o) && match o {
            Some(VKOutput::PrecommitAny) if w == r => of_votes::<Ctx>(c1, g, after(r), r, RoundCertificateType::Precommit, d1.vote_keeper.kv(r)),
            Some(VKOutput::SkipRound(_)) => of_votes::<Ctx>(c1, g, w, w, RoundCertificateType::Skip, d1.vote_keeper.kv(w)),
            Some(VKOutput::PrecommitValue(_)) if rv(w) > rv(r) => of_votes::<Ctx>(c1, g, w, w, RoundCertificateType::Skip, d1.vote_keeper.kv(w)),
            _ => c1 == c0,
        };
        assert(vote_applied::<Ctx>(d0.vote_keeper, d1.vote_keeper, v, r, false, o) && f(o));
    }
}

/// A round certificate made of votes: signatures of stored votes, each its own, one for a validator, no validator left out.
pub proof fn vote_stamps_fixed<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, kv: Seq<SignedVote<Ctx>>, i: int, j: int)
    requires of_votes::<Ctx>(e, h, enter, r, ty, kv),
    ensures
        e is Some,
        ({
            let y = e->Some_0;
            let gs = y.certificate.round_signatures@;
            &&& y.enter_round == enter && y.certificate.height == h && y.certificate.round == r && y.certificate.cert_type == ty
            &&& 0 <= i < gs.len() ==> exists|v: SignedVote<Ctx>| #[trigger] kv.contains(v) && (ty == RoundCertificateType::Precommit ==> v.message.typ == VoteType::Precommit)
                    && gs[i] == (RoundSignature::<Ctx> { vote_type: v.message.typ, value_id: v.message.value, address: v.message.validator_address, signature: v.signature })
            &&& 0 <= i < j < gs.len() ==> gs[i].address != gs[j].address
            &&& 0 <= j < kv.len() && (ty == RoundCertificateType::Precommit ==> kv[j].message.typ == VoteType::Precommit) ==>
                    exists|i: int| 0 <= i < gs.len() && (#[trigger] gs[i]).address == kv[j].message.validator_address
        }),
{
    let gs = e->Some_0.certificate.round_signatures@;
    if 0 <= i < gs.len() {
        let j = choose|j: int| 0 <= j < kv.len() && gs[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j]);
        assert(kv.contains(kv[j]));
    }
    if 0 <= j < kv.len() && (ty == RoundCertificateType::Precommit ==> kv[j].message.typ == VoteType::Precommit) { assert(belongs::<Ctx>(ty, kv[j])); }
}

/// A round certificate made of a certificate: its signatures, in their order.
pub proof fn stamps_fixed<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, enter: Round, ty: RoundCertificateType, x: ExtendedCommitCertificate<Ctx>, z: PolkaCertificate<Ctx>, i: int)
    ensures
        from_commit::<Ctx>(e, x, ty, enter) ==> ({
            let y = e->Some_0;
            let gs = y.certificate.round_signatures@;
            &&& e is Some && y.enter_round == enter && y.certificate.height == x.height && y.certificate.round == x.round && y.certificate.cert_type == ty && gs.len() == x.commit_signatures@.len()
            &&& 0 <= i < gs.len() ==> gs[i] == (RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: x.commit_signatures@[i].address, signature: x.commit_signatures@[i].signature })
        }),
        from_polka::<Ctx>(e, z) ==> ({
            let y = e->Some_0;
            let gs = y.certificate.round_signatures@;
            &&& e is Some && y.enter_round == z.round && y.certificate.height == z.height && y.certificate.round == z.round && y.certificate.cert_type == RoundCertificateType::Skip && gs.len() == z.polka_signatures@.len()
            &&& 0 <= i < gs.len() ==> gs[i] == (RoundSignature::<Ctx> { vote_type: VoteType::Prevote, value_id: NilOrVal::Val(z.value_id), address: z.polka_signatures@[i].address, signature: z.polka_signatures@[i].signature })
        }),
{
}

/// Certificates made of votes keep each vote's own signature, and trimming one drops the extensions only.
pub proof fn signatures_fixed<Ctx: Context>(v: SignedVote<Ctx>, k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, x: ExtendedCommitCertificate<Ctx>, y: CommitCertificate<Ctx>, i: int,
    c: PolkaCertificate<Ctx>, kv: Seq<SignedVote<Ctx>>)
    ensures
        round_sig::<Ctx>(v) == (RoundSignature::<Ctx> { vote_type: v.message.typ, value_id: v.message.value, address: v.message.validator_address, signature: v.signature }),
        polka_sig::<Ctx>(v) == (PolkaSignature::<Ctx> { address: v.message.validator_address, signature: v.signature }),
        says::<Ctx>(k, h, r, id)(v) == (v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id),
        votes_for::<Ctx>(k, id)(v) == (v.message.typ == k && v.message.value == id),
        trimmed::<Ctx>(x, y) ==> {
            &&& y.height == x.height && y.round == x.round && y.value_id == x.value_id && y.commit_signatures@.len() == x.commit_signatures@.len()
            &&& 0 <= i < x.commit_signatures@.len() ==> y.commit_signatures@[i].address == x.commit_signatures@[i].address && y.commit_signatures@[i].signature == x.commit_signatures@[i].signature
        },
        polka_made::<Ctx>(c, kv, h, r, id) == {
            &&& c.height == h && c.round == r && id == NilOrVal::Val(c.value_id)
            &&& c.polka_signatures@ == kv.filter(|v: SignedVote<Ctx>| v.message.typ == VoteType::Prevote && v.message.height == h && v.message.round == r && v.message.value == id)
                    .map_values(|v: SignedVote<Ctx>| PolkaSignature::<Ctx> { address: v.message.validator_address, signature: v.signature })
        },
{
    let p = |v: SignedVote<Ctx>| v.message.typ == VoteType::Prevote && v.message.height == h && v.message.round == r && v.message.value == id;
    assert(says::<Ctx>(VoteType::Prevote, h, r, id) =~= p);
    let f = |v: SignedVote<Ctx>| PolkaSignature::<Ctx> { address: v.message.validator_address, signature: v.signature };
    assert(kv.filter(p).map_values(f) =~= kv.filter(p).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v)));
}

/// What a call must do at once: start the precommit timer when two thirds have precommitted anything, and leave the propose step
/// when a proposal of the round can be voted on.
pub proof fn prompt_fixed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>)
    ensures prompt::<Ctx>(d0, m, d1) == ({
        let r = d0.round_state.round;
        let rs = d1.round_state;
        let all = |d: Driver<Ctx>| quorum(d.vote_keeper.vals(), voted::<Ctx>(d.vote_keeper.kv(r), VoteType::Precommit));
        // L22 and L28
        let votable = |d: Driver<Ctx>, at: Round, p: Proposal<Ctx>| p.pol_round == Round::Nil || (0 <= rv(p.pol_round) < rv(at)
            && quorum(d.vote_keeper.vals(), casts::<Ctx>(d.vote_keeper.kv(p.pol_round), VoteType::Prevote, NilOrVal::Val(p.value.spec_id()))));
        // whatever applies after the call: `left_fixed`
        &&& d1.live() && no_split::<Sh<Ctx>>(d1.me(), d1.st()) ==>
                settled_but::<Ctx>(d1.vote_keeper, d1.proposal_keeper, rs, ISet::empty(), Some(Past { vk: d0.vote_keeper, pk: d0.proposal_keeper, rs: d0.round_state }))
        &&& d0.live() && rs.round == r && rs.step != Step::Commit && !all(d0) && all(d1) ==> rs.scheduled_timeouts.has(TimeoutKind::Precommit)
        &&& d0.live() ==> (m matches Input::Proposal(p, _) ==> (p.message.round == r && d0.round_state.step == Step::Propose && votable(d0, r, p.message) ==> rs.step != Step::Propose))
        &&& m is NewRound && d1.live() && rs.step == Step::Propose ==> forall|i: int| 0 <= i < d1.proposal_keeper.props(rs.round).len() ==> !votable(d1, rs.round, (#[trigger] d1.proposal_keeper.props(rs.round)[i]).0.message)
    }),
{
}

/// What no call changes, and what every call keeps.
pub proof fn stays_fixed<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    requires d0.wf(), d1.wf(), stays::<Ctx>(d0, d1),
    ensures
        d1.me() == d0.me(), d0.log@@.is_prefix_of(d1.log@@), d1.validator_set == d0.validator_set, d1.address == d0.address, d1.ctx == d0.ctx, d1.threshold_params == d0.threshold_params,
        forall|v: t::Vote<Sh<Ctx>>| #[trigger] d0.st().votes.contains(v) ==> d1.st().votes.contains(v),
        forall|p: (t::Prop<Sh<Ctx>>, bool)| #[trigger] d0.st().props.contains(p) ==> d1.st().props.contains(p),
        ({
            let (a, b) = (d0.round_state, d1.round_state);
            &&& a.locked matches Some(l) ==> b.locked is Some && (b.locked == a.locked || rv(l.round) < rv(b.locked->Some_0.round))
            &&& a.valid matches Some(l) ==> b.valid is Some && rv(l.round) <= rv(b.valid->Some_0.round)
            &&& a.decision is Some ==> b.decision == a.decision
            &&& d0.st().round <= d1.st().round
        }),
{
    let (a, b) = (d0.round_state, d1.round_state);
    if a.locked is Some && b.locked is Some { lemma_rv(a.locked->Some_0.round, b.locked->Some_0.round); }
    if a.decision is Some { lemma_rv(a.decision->Some_0.round, b.decision->Some_0.round); }
}

/// What the keepers hold after an input that is not refused.
pub proof fn kept_fixed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>)
    ensures kept::<Ctx>(d0, m, d1) == ({
        let (vk0, vk1) = (d0.vote_keeper, d1.vote_keeper);
        &&& match m {
            Input::Proposal(p, ok) => proposal_kept::<Ctx>(d0.proposal_keeper, d1.proposal_keeper, p, ok),
            _ => d1.proposal_keeper == d0.proposal_keeper,
        }
        &&& match m {
            Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),
            Input::CommitCertificate(x) => {
                &&& poured::<Ctx>(vk0, vk1, x.round, x.spec_votes())
                // and what it has told, vote by vote: `told_fixed`
                &&& poured_told::<Ctx>(vk0, vk1, x.round, x.spec_votes(), d0.round_state.round)
                &&& forall|r: Round| #[trigger] vk1.commit_certificates.spec_get(r) == (if r == x.round { Some(x) } else { vk0.commit_certificates.spec_get(r) })
            },
            Input::PolkaCertificate(x) => {
                &&& poured::<Ctx>(vk0, vk1, x.round, x.spec_votes())
                &&& poured_told::<Ctx>(vk0, vk1, x.round, x.spec_votes(), d0.round_state.round)
                &&& vk1.commit_certificates == vk0.commit_certificates
            },
            _ => vk1 == vk0,
        }
    }),
{
}

pub proof fn keeping_fixed<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, pk0: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, p: SignedProposal<Ctx>, ok: Validity)
    ensures
        poured::<Ctx>(vk0, vk1, r, vs) == {
            &&& vk1.wf() && vk1.validator_set == vk0.validator_set && vk1.threshold_params == vk0.threshold_params
            &&& forall|q: Round| #[trigger] vk1.kv(q) == (if q == r { pour::<Ctx>(vk0.vals(), vk0.kv(r), vs) } else { vk0.kv(q) })
            &&& forall|a: Ctx::Address| #[trigger] vk1.evidence.pairs(a) == pour_pairs::<Ctx>(vk0.vals(), vk0.kv(r), vk0.evidence.pairs(a), vs, a)
            &&& forall|q: Round| q != r ==> #[trigger] vk1.polka(q) == vk0.polka(q)
            // the certificate kept for the round stays; without one, the vote that completes a polka makes it
            &&& ({
                let done = completes::<Ctx>(vk0.vals(), vk0.kv(r), vs);
                if vk0.polka(r) is Some { vk1.polka(r) == vk0.polka(r) }
                else if done is None { vk1.polka(r) is None }
                else { vk1.polka(r) is Some && polka_made::<Ctx>(vk1.polka(r)->Some_0, done->Some_0.1, done->Some_0.0.message.height, r, done->Some_0.0.message.value) }
            })
        },
        proposal_kept::<Ctx>(pk0, pk1, p, ok) == ({
            let g = p.message.round;
            &&& pk1.wf() && pk1.props(g) == stored::<Ctx>(pk0.props(g), p, ok)
            &&& forall|q: Round| q != g ==> #[trigger] pk1.props(q) == pk0.props(q)
            &&& match stored_result::<Ctx>(pk0.props(g), p, ok) {
                StoreProposalResult::Stored => pk1.evidence == pk0.evidence,
                StoreProposalResult::Equivocation { existing, conflicting } => exists|b: bool| evidence_added::<Ctx>(pk0.evidence, pk1.evidence, existing, conflicting, b),
            }
        }),
{
}

/// What the keeper has told after a certificate's votes: what it had, and, in the certificate's round, whatever one of them says when it is stored:
/// what `answer` gives for a vote that came alone, told already or not.
pub proof fn told_fixed<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, r: Round, q: Round, vs: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, now: Round, o: VKOutput<ValueId<Ctx>>)
    ensures
        poured_told::<Ctx>(vk0, vk1, r, vs, now) ==> vk1.said(q, o) == (vk0.said(q, o) || (q == r && pour_said::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o))),
        (forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) == (vk0.said(q, o) || (q == r && pour_said::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o))))
            ==> poured_told::<Ctx>(vk0, vk1, r, vs, now),
        !pour_said::<Ctx>(vk0.vals(), vk0.kv(r), Seq::empty(), now, o),
        pour_said::<Ctx>(vk0.vals(), vk0.kv(r), vs.push(v), now, o) == ({
            let kv = pour::<Ctx>(vk0.vals(), vk0.kv(r), vs.push(v));
            ||| pour_said::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o)
            ||| member(vk0.vals(), v.message.validator_address) && says_of::<Ctx>(vk0.vals(), kv, v, now) == Some(o)
        }),
{
    assert(vs.push(v).drop_last() =~= vs);
}

/// The first vote of a certificate that completes two thirds of prevotes for its value, with the votes stored by then.
pub proof fn completes_fixed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>)
    ensures
        completes::<Ctx>(vals, kv, Seq::empty()) is None,
        completes::<Ctx>(vals, kv, vs.push(v)) == ({
            let k = pour::<Ctx>(vals, kv, vs.push(v));
            if completes::<Ctx>(vals, kv, vs) is Some { completes::<Ctx>(vals, kv, vs) }
            else if member(vals, v.message.validator_address) && v.message.typ == VoteType::Prevote && v.message.value != NilOrVal::<ValueId<Ctx>>::Nil
                && 3 * power(vals, casts::<Ctx>(k, VoteType::Prevote, v.message.value)) > 2 * total(vals) { Some((v, k)) }
            else { None }
        }),
{
    assert(vs.push(v).drop_last() =~= vs);
}

/// The vote keeper after one vote.
pub proof fn vote_fixed<Ctx: Context>(k: VoteKeeper<Ctx>, k_: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round, over: bool, out: Option<VKOutput<ValueId<Ctx>>>)
    ensures
        answer::<Ctx>(k, v, now, over) == ({
            let (r, a) = (v.message.round, v.message.validator_address);
            let say = says_of::<Ctx>(k.vals(), added::<Ctx>(k.kv(r), v, over), v, now);
            if member(k.vals(), a) && (over || !conflicts::<Ctx>(k.kv(r), v)) && say is Some && !k.said(r, say->Some_0) { say } else { None }
        }),
        vote_applied::<Ctx>(k, k_, v, now, over, out) == ({
        let r = v.message.round;
        let a = v.message.validator_address;
        let kv = k.kv(r);
        let known = member(k.vals(), a);
        let clash = conflicts::<Ctx>(kv, v);
        let counts = known && (over || !clash);
        let say = says_of::<Ctx>(k.vals(), added::<Ctx>(k.kv(r), v, over), v, now);
        &&& k_.wf() && k_.validator_set == k.validator_set && k_.threshold_params == k.threshold_params && k_.commit_certificates == k.commit_certificates
        &&& forall|q: Round| q != r ==> #[trigger] k_.kv(q) == k.kv(q)
        &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| q != r ==> #[trigger] k_.said(q, o) == k.said(q, o)
        &&& forall|q: Round| q != r ==> #[trigger] k_.polka(q) == k.polka(q)
        &&& k_.kv(r) == (if known { added::<Ctx>(kv, v, over) } else { kv })
        // each thing is said once
        &&& out == (if counts && say is Some && !k.said(r, say->Some_0) { say } else { None })
        &&& forall|o: VKOutput<ValueId<Ctx>>| #[trigger] k_.said(r, o) == (k.said(r, o) || (counts && say == Some(o)))
        &&& if counts && v.message.typ == VoteType::Prevote && k.polka(r) is None && v.message.value is Val && quorum(k.vals(), casts::<Ctx>(k_.kv(r), VoteType::Prevote, v.message.value)) {
            &&& k_.polka(r) matches Some(c)
            &&& c.height == v.message.height && c.round == r && NilOrVal::Val(c.value_id) == v.message.value
            &&& c.polka_signatures@ == k_.kv(r).filter(says::<Ctx>(VoteType::Prevote, v.message.height, r, v.message.value)).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v))
        } else { k_.polka(r) == k.polka(r) }
        &&& k_.evidence.pairs(a) == (if known && clash { with_pair(k.evidence.pairs(a), kv[idx::<Ctx>(kv, v.message.typ, a)], v) } else { k.evidence.pairs(a) })
        &&& forall|b: Ctx::Address| b != a ==> #[trigger] k_.evidence.pairs(b) == k.evidence.pairs(b)
    }),
{
}

/// A height's beginning: this process, at round 0 not started, with nothing received, sent, or kept.
pub proof fn begun_fixed<Ctx: Context>(d: Driver<Ctx>, h: Ctx::Height, vs: Ctx::ValidatorSet, a: Ctx::Address, p: spec_fn(int) -> Ctx::Address, r: Round, x: Ctx::Address, o: VKOutput<ValueId<Ctx>>, k: TimeoutKind)
    requires begun::<Ctx>(d, h, vs, a, p),
    ensures
        d.wf(), d.orderly@, d.me() == (Me::<Sh<Ctx>> { addr: a, height: h, vals: powers(vs.vals()), proposer: p }), d.st() == init_node::<Sh<Ctx>>(),
        d.log@@.len() == 0, d.followed().len() == 0, d.handed().len() == 0, d.heard().len() == 0,
        d.address == a, d.validator_set == vs, d.round_state.height == h, d.round_state.round == Round::Nil,
        d.proposer is None, d.round_certificate is None, d.last_prevote is None, d.last_precommit is None,
        d.round_state.step == Step::Unstarted, d.round_state.locked is None, d.round_state.valid is None, d.round_state.decision is None, d.pending_inputs@.len() == 0,
        !d.round_state.scheduled_timeouts.has(k),
        d.vote_keeper.kv(r).len() == 0, !d.vote_keeper.said(r, o), d.vote_keeper.polka(r) is None, d.vote_keeper.commit_certificates.spec_get(r) is None, d.proposal_keeper.props(r).len() == 0,
        d.vote_keeper.evidence.pairs(x).len() == 0, d.proposal_keeper.evidence.pairs(x).len() == 0,
{
}

/// The calls about evidence.
pub proof fn evidence_calls_fixed<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, v: SignedVote<Ctx>, e: Option<DoubleVote<Ctx>>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>, kept: bool, ve: VoteEvidenceMap<Ctx>, pe: EvidenceMap<Ctx>)
    ensures
        vote_compared::<Ctx>(d0, v, d1, e) == ({
            let a = v.message.validator_address;
            let kv = d0.vote_keeper.kv(v.message.round);
            let ps = d0.vote_keeper.evidence.pairs(a);
            let new = conflicts::<Ctx>(kv, v) && !in_pairs(ps, v) && ps.len() < 3;
            &&& d1 == (Driver::<Ctx> { vote_keeper: VoteKeeper::<Ctx> { evidence: d1.vote_keeper.evidence, ..d0.vote_keeper }, ..d0 })
            &&& e == (if new { Some((kv[idx::<Ctx>(kv, v.message.typ, a)], v)) } else { None })
            &&& d1.vote_keeper.evidence.pairs(a) == (if new { ps.push(e->Some_0) } else { ps })
            &&& forall|b: Ctx::Address| b != a ==> #[trigger] d1.vote_keeper.evidence.pairs(b) == d0.vote_keeper.evidence.pairs(b)
        }),
        proposals_recorded::<Ctx>(d0, x, y, d1, kept) == {
            &&& d1 == (Driver::<Ctx> { proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
            &&& evidence_added::<Ctx>(d0.proposal_keeper.evidence, d1.proposal_keeper.evidence, x, y, kept)
        },
        vote_evidence_taken::<Ctx>(d0, d1, ve) == {
            &&& d1 == (Driver::<Ctx> { vote_keeper: VoteKeeper::<Ctx> { evidence: d1.vote_keeper.evidence, ..d0.vote_keeper }, ..d0 })
            &&& ve == d0.vote_keeper.evidence && forall|a: Ctx::Address| (#[trigger] d1.vote_keeper.evidence.pairs(a)).len() == 0
        },
        proposal_evidence_taken::<Ctx>(d0, d1, pe) == {
            &&& d1 == (Driver::<Ctx> { proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
            &&& pe == d0.proposal_keeper.evidence && forall|a: Ctx::Address| (#[trigger] d1.proposal_keeper.evidence.pairs(a)).len() == 0
        },
{
}

// ---------------------------------------------------------------
// What is shown was given
// ---------------------------------------------------------------

/// What a call brings: an input that is not refused brings its message, or its certificate with the votes it stands for.
pub proof fn brings_fixed<Ctx: Context>(c: Me<Sh<Ctx>>, m: Input<Ctx>, o: Result<Vec<Output<Ctx>>, Error<Ctx>>, k: Call<Ctx>, v: SignedVote<Ctx>, x: ExtendedCommitCertificate<Ctx>, p: SignedProposal<Ctx>)
    ensures
        brings::<Ctx>(c, k).votes.contains(v) == (k matches Call::Process(m, _) && eligible::<Ctx>(c, m) && match m {
            Input::Vote(w) => w == v, Input::CommitCertificate(z) => z.spec_votes().contains(v), Input::PolkaCertificate(z) => z.spec_votes().contains(v), _ => false }),
        brings::<Ctx>(c, k).commits.contains(x) == (k matches Call::Process(m, _) && m == Input::<Ctx>::CommitCertificate(x) && eligible::<Ctx>(c, m)),
        brings::<Ctx>(c, k).proposals.contains(p) == (k matches Call::Process(m, _) && eligible::<Ctx>(c, m) && (m matches Input::Proposal(q, _) && q == p)),
        brings::<Ctx>(c, k).compared.contains(v) == (k matches Call::CompareVote(w, _) && w == v),
        brings::<Ctx>(c, k).recorded.contains(p) == (k matches Call::RecordProposals(q, q_, _) && (q == p || q_ == p)),
{
}

/// What a run's calls brought.
pub proof fn given_fixed<Ctx: Context>(r: Run<Ctx>, n: int, v: SignedVote<Ctx>, x: ExtendedCommitCertificate<Ctx>, p: SignedProposal<Ctx>)
    ensures
        given_by::<Ctx>(r, n).votes.contains(v) == exists|i: int| 0 <= i < n && brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]).votes.contains(v),
        given_by::<Ctx>(r, n).commits.contains(x) == exists|i: int| 0 <= i < n && brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]).commits.contains(x),
        given_by::<Ctx>(r, n).proposals.contains(p) == exists|i: int| 0 <= i < n && brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]).proposals.contains(p),
        given_by::<Ctx>(r, n).compared.contains(v) == exists|i: int| 0 <= i < n && brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]).compared.contains(v),
        given_by::<Ctx>(r, n).recorded.contains(p) == exists|i: int| 0 <= i < n && brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]).recorded.contains(p),
{
    assert forall|i: int| brings::<Ctx>(r.at[0].me(), #[trigger] r.calls[i]) == brought_at::<Ctx>(r, i) by {}
    let g = given_by::<Ctx>(r, n);
    if g.votes.contains(v) { let i = choose|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).votes.contains(v); assert(brings::<Ctx>(r.at[0].me(), r.calls[i]).votes.contains(v)); }
    if g.commits.contains(x) { let i = choose|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).commits.contains(x); assert(brings::<Ctx>(r.at[0].me(), r.calls[i]).commits.contains(x)); }
    if g.proposals.contains(p) { let i = choose|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).proposals.contains(p); assert(brings::<Ctx>(r.at[0].me(), r.calls[i]).proposals.contains(p)); }
    if g.compared.contains(v) { let i = choose|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).compared.contains(v); assert(brings::<Ctx>(r.at[0].me(), r.calls[i]).compared.contains(v)); }
    if g.recorded.contains(p) { let i = choose|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).recorded.contains(p); assert(brings::<Ctx>(r.at[0].me(), r.calls[i]).recorded.contains(p)); }
}

/// Nothing is shown that was not given: stored votes, certificates and proposals, the signatures in the certificates that the
/// driver makes, and the evidence.
pub proof fn shown_fixed<Ctx: Context>(m: Machine<Ctx>, r: Round, i: int, j: int, a: Ctx::Address)
    requires shows_only_given::<Ctx>(m),
    ensures ({
        let g = given_by::<Ctx>(m.run@, m.run@.calls.len() as int);
        let (vk, pk, h) = (m.driver.vote_keeper, m.driver.proposal_keeper, m.driver.round_state.height);
        &&& 0 <= i < vk.kv(r).len() ==> g.votes.contains(vk.kv(r)[i])
        &&& vk.commit_certificates.spec_get(r) matches Some(x) ==> x.round == r && g.commits.contains(x)
        &&& 0 <= i < pk.props(r).len() ==> g.proposals.contains(pk.props(r)[i].0)
        // a polka certificate: two thirds, no one twice, and the signature of each one's own prevote for the value
        &&& vk.polka(r) matches Some(c) ==> {
            let ss = c.polka_signatures@;
            &&& c.height == h && c.round == r && 3 * power(vk.vals(), |a: Ctx::Address| exists|i: int| 0 <= i < ss.len() && (#[trigger] ss[i]).address == a) > 2 * total(vk.vals())
            &&& 0 <= i < j < ss.len() ==> ss[i].address != ss[j].address
            &&& 0 <= i < ss.len() ==> exists|v: SignedVote<Ctx>| #[trigger] g.votes.contains(v) && v.signature == ss[i].signature && v.message.validator_address == ss[i].address
                    && v.message.typ == VoteType::Prevote && v.message.height == h && v.message.round == r && v.message.value == NilOrVal::Val(c.value_id)
        }
        // the round certificate: the signature of each one's own vote for the round
        &&& m.driver.round_certificate matches Some(e) ==> {
            let ss = e.certificate.round_signatures@;
            &&& e.certificate.height == h
            &&& 0 <= i < ss.len() ==> exists|v: SignedVote<Ctx>| #[trigger] g.votes.contains(v) && v.signature == ss[i].signature && v.message.validator_address == ss[i].address
                    && v.message.typ == ss[i].vote_type && v.message.height == h && v.message.round == e.certificate.round && v.message.value == ss[i].value_id
        }
        &&& 0 <= i < vk.evidence.pairs(a).len() ==> {
            let x = vk.evidence.pairs(a)[i];
            let (v, w) = (x.0.message, x.1.message);
            &&& (g.votes.contains(x.0) || g.compared.contains(x.0)) && (g.votes.contains(x.1) || g.compared.contains(x.1))
            &&& v.validator_address == a && w.validator_address == a && v.typ == w.typ && v.round == w.round && v.value != w.value
        }
        &&& 0 <= i < pk.evidence.pairs(a).len() ==> {
            let x = pk.evidence.pairs(a)[i];
            let (v, w) = (x.0.message, x.1.message);
            // recorded by the host, or received from the validator and different
            ||| g.recorded.contains(x.0) && g.recorded.contains(x.1)
            ||| g.proposals.contains(x.0) && g.proposals.contains(x.1) && v.validator_address == a && w.validator_address == a && v.height == w.height && v.round == w.round && v != w
        }
    }),
{
    let g = given_by::<Ctx>(m.run@, m.run@.calls.len() as int);
    let (vk, h) = (m.driver.vote_keeper, m.driver.round_state.height);
    if let Some(c) = vk.polka(r) {
        let ss = c.polka_signatures@;
        assert(polka_given::<Ctx>(c, h, r, vk.vals(), g));
        t::lemma_power_ext(vk.vals(), polka_signers::<Ctx>(c), |a: Ctx::Address| exists|i: int| 0 <= i < ss.len() && (#[trigger] ss[i]).address == a);
        if 0 <= i < ss.len() { assert(signed_vote::<Ctx>(g, VoteType::Prevote, h, r, NilOrVal::Val(c.value_id), ss[i].address, ss[i].signature)); }
    }
    if let Some(e) = m.driver.round_certificate {
        let ss = e.certificate.round_signatures@;
        if 0 <= i < ss.len() { assert(signed_vote::<Ctx>(g, ss[i].vote_type, h, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature)); }
    }
}

// ---------------------------------------------------------------
// What is kept of what was given
// ---------------------------------------------------------------

/// What the inputs bring, input by input: each vote of the height and of a validator, each certificate's votes over what they contradict, each proposal, and
/// the last commit certificate.
pub proof fn brought_fixed<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, q: Round)
    ensures
        votes_of::<Ctx>(c, Seq::empty(), q).len() == 0, proposals_of::<Ctx>(c, Seq::empty(), q).len() == 0, commit_of::<Ctx>(c, Seq::empty(), q) is None,
        votes_of::<Ctx>(c, ms.push(m), q) == ({
            let kv = votes_of::<Ctx>(c, ms, q);
            if let Input::Vote(v) = m {
                if v.message.height == c.height && v.message.round == q && member(c.vals, v.message.validator_address) { added::<Ctx>(kv, v, false) } else { kv }
            } else if let Input::CommitCertificate(x) = m {
                if x.height == c.height && x.round == q { pour::<Ctx>(c.vals, kv, x.spec_votes()) } else { kv }
            } else if let Input::PolkaCertificate(x) = m {
                if x.height == c.height && x.round == q { pour::<Ctx>(c.vals, kv, x.spec_votes()) } else { kv }
            } else { kv }
        }),
        proposals_of::<Ctx>(c, ms.push(m), q) == (if let Input::Proposal(p, ok) = m {
                if p.message.height == c.height && p.message.round == q { stored::<Ctx>(proposals_of::<Ctx>(c, ms, q), p, ok) } else { proposals_of::<Ctx>(c, ms, q) }
            } else { proposals_of::<Ctx>(c, ms, q) }),
        commit_of::<Ctx>(c, ms.push(m), q) == (if let Input::CommitCertificate(x) = m {
                if x.height == c.height && x.round == q { Some(x) } else { commit_of::<Ctx>(c, ms, q) }
            } else { commit_of::<Ctx>(c, ms, q) }),
{
    assert(ms.push(m).drop_last() =~= ms);
}

/// The driver holds exactly what storing the inputs one after the other gives, and what it made of it stays from call to call.
pub proof fn forgets_fixed<Ctx: Context>(m: Machine<Ctx>)
    ensures forgets_nothing::<Ctx>(m) == ({
        let (d, c) = (m.driver, m.driver.me());
        &&& counted_from_inputs::<Ctx>(m)
        &&& matches_history::<Ctx>(m.driver, history::<Ctx>(m.run@.at[0].me(), m.given@@))
        &&& forall|q: Round| #[trigger] d.vote_keeper.kv(q) == votes_of::<Ctx>(c, m.given@@, q)
        &&& forall|q: Round| #[trigger] d.proposal_keeper.props(q) == proposals_of::<Ctx>(c, m.given@@, q)
        &&& forall|q: Round| #[trigger] d.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(c, m.given@@, q)
        &&& forall|x: int| 0 <= x < m.run@.calls.len() ==> {
                let k = #[trigger] m.run@.calls[x];
                let (a, b) = (m.run@.at[x], m.run@.at[x + 1]);
                &&& forall|q: Round| (#[trigger] a.vote_keeper.polka(q)) is Some ==> b.vote_keeper.polka(q) == a.vote_keeper.polka(q)
                &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] a.vote_keeper.said(q, o) ==> b.vote_keeper.said(q, o)
                &&& k is TakeVoteEvidence || forall|x: Ctx::Address| (#[trigger] a.vote_keeper.evidence.pairs(x)).is_prefix_of(b.vote_keeper.evidence.pairs(x))
                &&& k is TakeProposalEvidence || forall|x: Ctx::Address| (#[trigger] a.proposal_keeper.evidence.pairs(x)).is_prefix_of(b.proposal_keeper.evidence.pairs(x))
            }
    }),
{
    hide(counted_from_inputs);
    hide(matches_history);
    hide(history);
    let holds = holds_given::<Ctx>(m.driver, m.given@@);
    let calls = forall|x: int| 0 <= x < m.run@.calls.len() ==> remembers_all::<Ctx>(m.run@.at[x], #[trigger] m.run@.calls[x], m.run@.at[x + 1]);
    assert(forgets_nothing::<Ctx>(m) == (counted_from_inputs::<Ctx>(m) && matches_history::<Ctx>(m.driver, history::<Ctx>(m.run@.at[0].me(), m.given@@)) && holds && calls));
}


// ---------------------------------------------------------------
// Equations without reachability assumptions
// ---------------------------------------------------------------

/// IDs on votes range over the whole ID type. No value preimage is required.
pub proof fn optional_id_fixed<Id>(x: NilOrVal<Id>)
    ensures idv(x) == match x { NilOrVal::Nil => None, NilOrVal::Val(y) => Some(y) },
{
}

// Decoding outputs and reading timer bits

pub proof fn equation_round_of(r: int)
    ensures round_of(r) == ({
        if r < 0 { Round::Nil } else { Round::Some(r as u32) }
    }),
{
}

pub proof fn equation_kind_of(c: t::Clock)
    ensures kind_of(c) == ({
        match c { t::Clock::Propose => TimeoutKind::Propose, t::Clock::Prevote => TimeoutKind::Prevote, t::Clock::Precommit => TimeoutKind::Precommit }
    }),
{
}

pub proof fn equation_vote_of<Ctx: Context>(v: t::Vote<Sh<Ctx>>)
    ensures vote_of::<Ctx>(v) == ({
        Vote {
            typ: match v.kind { t::Kind::Prevote => VoteType::Prevote, t::Kind::Precommit => VoteType::Precommit },
            height: v.height, round: round_of(v.round), value: match v.id { Some(x) => NilOrVal::Val(x), None => NilOrVal::Nil },
            validator_address: v.from, extension: None,
        }
    }),
{
}

pub proof fn equation_prop_of<Ctx: Context>(p: t::Prop<Sh<Ctx>>)
    ensures prop_of::<Ctx>(p) == ({
        Proposal { height: p.height, round: round_of(p.round), value: p.value, pol_round: round_of(p.pol), validator_address: p.from }
    }),
{
}

pub proof fn equation_raise<Ctx: Context>(h: Ctx::Height, x: t::Out<Sh<Ctx>>)
    ensures raise::<Ctx>(h, x) == ({
        match x {
            t::Out::NewRound(r) => Output::NewRound(h, round_of(r)),
            t::Out::Net(t::Msg::Prop(p)) => Output::Propose(prop_of::<Ctx>(p)),
            t::Out::Net(t::Msg::Vote(v)) => Output::Vote(vote_of::<Ctx>(v)),
            t::Out::Decide(r, p) => Output::Decide(round_of(r), prop_of::<Ctx>(p)),
            t::Out::Schedule(c, r) => Output::ScheduleTimeout(Timeout { kind: kind_of(c), round: round_of(r) }),
            t::Out::GetValue(r) => Output::GetValue(h, round_of(r), Timeout { kind: TimeoutKind::Propose, round: round_of(r) }),
        }
    }),
{
}

pub proof fn equation_raise_all<Ctx: Context>(h: Ctx::Height, xs: Seq<t::Out<Sh<Ctx>>>)
    ensures raise_all::<Ctx>(h, xs) == ({
        xs.map_values(|x: t::Out<Sh<Ctx>>| raise::<Ctx>(h, x))
    }),
{
}

pub proof fn equation_lower_all<Ctx: Context>(os: Seq<Output<Ctx>>)
    ensures lower_all::<Ctx>(os) == ({
        os.map_values(|o: Output<Ctx>| lower::<Ctx>(o))
    }),
{
}

pub proof fn equation_clock_v(k: TimeoutKind)
    ensures clock_v(k) == ({
        match k { TimeoutKind::Propose => t::Clock::Propose, TimeoutKind::Prevote => t::Clock::Prevote, _ => t::Clock::Precommit }
    }),
{
}

pub proof fn equation_bit_of(k: TimeoutKind)
    ensures bit_of(k) == ({
        match k { TimeoutKind::Propose => Some(1u8), TimeoutKind::Prevote => Some(2u8), TimeoutKind::Precommit => Some(4u8), _ => None }
    }),
{
}

pub proof fn equation_stepv(s: Step)
    ensures stepv(s) == ({
        match s { Step::Unstarted => n::Step::Unstarted, Step::Propose => n::Step::Propose, Step::Prevote => n::Step::Prevote,
            Step::Precommit => n::Step::Precommit, Step::Commit => n::Step::Commit }
    }),
{
}

pub proof fn equation_at_v<Ctx: Context>(x: Option<RoundValue<Ctx::Value>>)
    ensures at_v::<Ctx>(x) == ({
        match x { Some(v) => Some(At { value: v.value, round: rv(v.round) }), None => None }
    }),
{
}

pub proof fn equation_timers_v(t: ScheduledTimeouts)
    ensures timers_v(t) == ({
        ISet::new(|c: Clock| match c { Clock::Propose => t.has(TimeoutKind::Propose), Clock::Prevote => t.has(TimeoutKind::Prevote), Clock::Precommit => t.has(TimeoutKind::Precommit) })
    }),
{
}

// Lookup on any sequence, including one with duplicate keys

pub proof fn equation_keyed<K, V>(e: Seq<(K, V)>)
    ensures keyed::<K, V>(e) == ({
        forall|i: int, j: int| 0 <= i < e.len() && 0 <= j < e.len() && i != j ==> (#[trigger] e[i]).0 != (#[trigger] e[j]).0
    }),
{
}

pub proof fn equation_find<K, V>(e: Seq<(K, V)>, k: K)
    ensures find::<K, V>(e, k) == ({
        if e.len() == 0 { -1 } else if e.last().0 == k { e.len() - 1 } else { find(e.drop_last(), k) }
    }),
{
}

pub proof fn equation_at<K, V>(e: Seq<(K, V)>, k: K)
    ensures at::<K, V>(e, k) == ({
        if find(e, k) >= 0 { Some(e[find(e, k)].1) } else { None }
    }),
{
}

pub proof fn equation_place<Ctx: Context>(ps: Props<Ctx>, m: Proposal<Ctx>)
    ensures place::<Ctx>(ps, m) == ({
        if ps.len() == 0 { -1 } else {
            let i = place::<Ctx>(ps.drop_last(), m);
            if i >= 0 { i } else if ps.last().0.message == m { ps.len() - 1 } else { -1 }
        }
    }),
{
}

pub proof fn equation_place_id<Ctx: Context>(ps: Props<Ctx>, id: ValueId<Ctx>)
    ensures place_id::<Ctx>(ps, id) == ({
        if ps.len() == 0 { -1 } else {
            let i = place_id::<Ctx>(ps.drop_last(), id);
            if i >= 0 { i } else if ps.last().0.message.value.spec_id() == id { ps.len() - 1 } else { -1 }
        }
    }),
{
}

pub proof fn equation_proposal_accused<Ctx: Context>(e: EvidenceMap<Ctx>)
    ensures e.accused() == ({
        e.map.entries@.map_values(|e: (Ctx::Address, Vec<DoubleProposal<Ctx>>)| e.0)
    }),
{
}

pub proof fn equation_vote_accused<Ctx: Context>(e: VoteEvidenceMap<Ctx>)
    ensures e.accused() == ({
        e.map.entries@.map_values(|e: (Ctx::Address, Vec<DoubleVote<Ctx>>)| e.0)
    }),
{
}

// Each record in the driver invariant

pub proof fn equation_me<Ctx: Context>(d: Driver<Ctx>)
    ensures d.me() == ({
        match d.log@.consts() { Who::Correct(c) => c, _ => arbitrary() }
    }),
{
}

pub proof fn equation_st<Ctx: Context>(d: Driver<Ctx>)
    ensures d.st() == ({
        state_of::<Sh<Ctx>>(d.log@)
    }),
{
}

pub proof fn equation_handed<Ctx: Context>(d: Driver<Ctx>)
    ensures d.handed() == ({
        outs::<Sh<Ctx>>(d.log@@)
    }),
{
}

pub proof fn equation_heard<Ctx: Context>(d: Driver<Ctx>)
    ensures d.heard() == ({
        ins::<Sh<Ctx>>(d.log@@)
    }),
{
}

pub proof fn equation_followed<Ctx: Context>(d: Driver<Ctx>)
    ensures d.followed() == ({
        rules::<Sh<Ctx>>(d.log@@)
    }),
{
}

pub proof fn equation_live<Ctx: Context>(d: Driver<Ctx>)
    ensures d.live() == ({
        d.proposer matches Some(p) && member(powers(d.validator_set.vals()), p)
    }),
{
}

pub proof fn equation_state<Ctx: Context>(d: Driver<Ctx>)
    ensures d.state() == ({
        Node {
            round: d.st().round,
            step: stepv(d.round_state.step),
            locked: at_v::<Ctx>(d.round_state.locked),
            valid: at_v::<Ctx>(d.round_state.valid),
            decision: at_v::<Ctx>(d.round_state.decision),
            asked: d.st().asked,
            timers: timers_v(d.round_state.scheduled_timeouts),
            votes: d.st().votes,
            props: d.st().props,
        }
    }),
{
}

pub proof fn equation_state_match<Ctx: Context>(d: Driver<Ctx>)
    ensures d.state_match() == ({
        let c = d.me();
        let s = d.st();
        let rs = d.round_state;
        &&& same::<Ctx>(rs, s)
        &&& votes_in::<Ctx>(c, d.vote_keeper, s) && d.certificates_held()
        &&& props_in::<Ctx>(c, d.proposal_keeper, s)
        &&& d.live() ==> rs.round != Round::Nil && rv(rs.round) == s.round
        &&& d.proposer is None ==> rs.round == Round::Nil && rs.step == Step::Unstarted && s.round == 0
    }),
{
}

pub proof fn equation_held<Ctx: Context>(d: Driver<Ctx>)
    ensures d.held() == ({
        let c = d.me();
        let s = d.st();
        let rs = d.round_state;
        &&& log_ok::<Sh<Ctx>>(d.log@, c)
        &&& c.addr == d.address && c.height == rs.height && c.vals == powers(d.validator_set.vals())
        &&& d.vote_keeper.validator_set == d.validator_set && standard(d.threshold_params)
        &&& d.state_match()
        &&& sane::<Sh<Ctx>>(s) && decided_as::<Sh<Ctx>>(d.handed(), s) && own_words::<Sh<Ctx>>(d.handed(), c)
        &&& last_ok::<Ctx>(d.last_prevote, VoteType::Prevote, c, s, 2)
        &&& last_ok::<Ctx>(d.last_precommit, VoteType::Precommit, c, s, 3)
        &&& forall|j: int| 0 <= j < d.pending_inputs@.len() ==> grounded::<Ctx>(c, s, #[trigger] d.pending_inputs@[j])
        &&& d.round_certificate matches Some(e) ==> justifies::<Ctx>(c, s, e)
    }),
{
}

pub proof fn equation_past<Ctx: Context>(d: Driver<Ctx>)
    ensures d.past() == ({
        Past { vk: d.vote_keeper, pk: d.proposal_keeper, rs: d.round_state }
    }),
{
}

pub proof fn equation_on_course<Ctx: Context>(d: Driver<Ctx>)
    ensures d.on_course() == ({
        d.orderly@ ==> (d.proposer is None ==> nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper)) && (d.proposer is Some ==> d.live())
    }),
{
}

pub proof fn equation_certificates_held<Ctx: Context>(d: Driver<Ctx>)
    ensures d.certificates_held() == ({
        forall|r: Round| (#[trigger] d.vote_keeper.commit_certificates.spec_get(r)) matches Some(x) ==> cert_votes_in::<Ctx>(d.me(), d.st(), x)
    }),
{
}

pub proof fn equation_wf<Ctx: Context>(d: Driver<Ctx>)
    ensures d.wf() == ({
        &&& d.held()
        &&& d.pending_inputs@.len() == 0
        &&& d.on_course()
        &&& no_split::<Sh<Ctx>>(d.me(), d.st()) ==> {
                &&& spoken::<Ctx>(d.vote_keeper)
                &&& d.orderly@ && d.proposer is Some ==> settled_but::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state, ISet::empty(), None)
            }
    }),
{
}

pub proof fn equation_sane<D: Dom>(s: Node<D>)
    ensures sane::<D>(s) == ({
        let ok = |l: Option<t::At<D>>| l matches Some(a) ==> 0 <= a.round <= s.round && (a.round == s.round ==> n::rank(s.step) >= 3);
        0 <= s.round && ok(s.locked) && ok(s.valid)
    }),
{
}

pub proof fn equation_decided_as<D: Dom>(xs: Seq<t::Out<D>>, s: Node<D>)
    ensures decided_as::<D>(xs, s) == ({
        forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k] matches t::Out::Decide(r, p) ==> s.decision == Some(t::At::<D> { value: p.value, round: p.round }))
    }),
{
}

pub proof fn equation_own_words<D: Dom>(xs: Seq<t::Out<D>>, c: Me<D>)
    ensures own_words::<D>(xs, c) == ({
        forall|k: int| 0 <= k < xs.len() ==> match #[trigger] xs[k] {
            t::Out::Net(t::Msg::Vote(v)) => v.from == c.addr && v.height == c.height,
            t::Out::Net(t::Msg::Prop(p)) => p.from == c.addr && p.height == c.height,
            _ => true,
        }
    }),
{
}

pub proof fn equation_cert_votes_in<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, x: ExtendedCommitCertificate<Ctx>)
    ensures cert_votes_in::<Ctx>(c, s, x) == ({
        &&& quorum(c.vals, commit_signers::<Ctx>(x))
        &&& forall|i: int| 0 <= i < x.commit_signatures@.len() ==> s.votes.contains(n::mkvote::<Sh<Ctx>>(t::Kind::Precommit, c.height, rv(x.round), Some(x.value_id), (#[trigger] x.commit_signatures@[i]).address))
    }),
{
}

pub proof fn equation_last_ok<Ctx: Context>(last: Option<Vote<Ctx>>, k: VoteType, c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, step: int)
    ensures last_ok::<Ctx>(last, k, c, s, step) == ({
        last matches Some(v) ==> v.typ == k && v.height == c.height && (rv(v.round) < s.round || (rv(v.round) == s.round && n::rank(s.step) >= step))
    }),
{
}

pub proof fn equation_nothing_yet<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>)
    ensures nothing_yet::<Ctx>(vk, pk) == ({
        &&& forall|r: Round| (#[trigger] vk.kv(r)).len() == 0
        &&& forall|r: Round, o: VKOutput<ValueId<Ctx>>| !#[trigger] vk.said(r, o)
        &&& forall|r: Round| (#[trigger] vk.polka(r)) is None
        &&& forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) is None
        &&& forall|r: Round| (#[trigger] pk.props(r)).len() == 0
    }),
{
}

pub proof fn equation_votes_in<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>)
    ensures votes_in::<Ctx>(c, vk, s) == ({
        &&& vk.wf() && vk.vals() == c.vals
        &&& vk.kv(Round::Nil).len() == 0
        &&& forall|r: Round, i: int| 0 <= i < vk.kv(r).len() ==> {
            let v = (#[trigger] vk.kv(r)[i]).message;
            v.height == c.height && s.votes.contains(vote_v::<Ctx>(v))
        }
        &&& forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) matches Some(x) ==> {
            &&& x.height == c.height && r != Round::Nil
            &&& n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Precommit, c.height, rv(r), Some(x.value_id))
        }
    }),
{
}

pub proof fn equation_prop_in<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, p: Proposal<Ctx>, ok: bool)
    ensures prop_in::<Ctx>(c, s, p, ok) == ({
        n::has_prop::<Sh<Ctx>>(c, s, prop_v::<Ctx>(p), ok)
    }),
{
}

pub proof fn equation_props_in<Ctx: Context>(c: Me<Sh<Ctx>>, pk: ProposalKeeper<Ctx>, s: Node<Sh<Ctx>>)
    ensures props_in::<Ctx>(c, pk, s) == ({
        &&& pk.wf()
        &&& pk.props(Round::Nil).len() == 0
        &&& forall|r: Round, i: int| 0 <= i < pk.props(r).len() ==> {
            let x = #[trigger] pk.props(r)[i];
            x.0.message.round == r && prop_in::<Ctx>(c, s, x.0.message, x.1 == Validity::Valid)
        }
    }),
{
}

pub proof fn equation_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>)
    ensures grounded::<Ctx>(c, s, d) == ({
        let r = rv(d.0);
        let quorum = |k: t::Kind, q: int, id: Option<ValueId<Ctx>>| n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, k, c.height, q, id);
        &&& d.0 != Round::Nil
        &&& match d.1 {
            RoundInput::Proposal(p) => p.round == d.0 && prop_in::<Ctx>(c, s, p, true),
            RoundInput::InvalidProposal => exists|p: t::Prop<Sh<Ctx>>| #[trigger] n::has_prop::<Sh<Ctx>>(c, s, p, false) && p.round == r && p.pol == -1,
            RoundInput::ProposalAndPolkaPrevious(p) => p.round == d.0 && prop_in::<Ctx>(c, s, p, true)
                && (rv(p.pol_round) >= 0 ==> quorum(t::Kind::Prevote, rv(p.pol_round), Some(pid::<Ctx>(p)))),
            RoundInput::InvalidProposalAndPolkaPrevious(p) => p.round == d.0 && prop_in::<Ctx>(c, s, p, false)
                && (rv(p.pol_round) >= 0 ==> quorum(t::Kind::Prevote, rv(p.pol_round), Some(pid::<Ctx>(p)))),
            RoundInput::PolkaAny => n::has_any::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Prevote, c.height, r),
            RoundInput::PolkaNil => quorum(t::Kind::Prevote, r, None),
            RoundInput::ProposalAndPolkaCurrent(p) => p.round == d.0 && prop_in::<Ctx>(c, s, p, true) && quorum(t::Kind::Prevote, r, Some(pid::<Ctx>(p))),
            RoundInput::PrecommitAny => n::has_any::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Precommit, c.height, r),
            RoundInput::ProposalAndPrecommitValue(p) => prop_in::<Ctx>(c, s, p, true) && quorum(t::Kind::Precommit, rv(p.round), Some(pid::<Ctx>(p))),
            _ => false,
        }
    }),
{
}

pub proof fn equation_more<D: Dom>(s0: Node<D>, s: Node<D>)
    ensures more::<D>(s0, s) == ({
        &&& forall|v: t::Vote<D>| #[trigger] s0.votes.contains(v) ==> s.votes.contains(v)
        &&& forall|p: (t::Prop<D>, bool)| #[trigger] s0.props.contains(p) ==> s.props.contains(p)
    }),
{
}

// From initialization through each process call

pub proof fn equation_begun<Ctx: Context>(d: Driver<Ctx>, height: Ctx::Height, validator_set: Ctx::ValidatorSet, address: Ctx::Address, proposer: spec_fn(int) -> Ctx::Address)
    ensures begun::<Ctx>(d, height, validator_set, address, proposer) == ({
        &&& d.wf() && d.orderly@
        &&& d.me() == (Me::<Sh<Ctx>> { addr: address, height, vals: powers(validator_set.vals()), proposer })
        &&& d.st() == init_node::<Sh<Ctx>>()
        &&& d.followed().len() == 0 && d.handed().len() == 0 && d.heard().len() == 0 && d.log@@.len() == 0
        &&& d.address == address && d.validator_set == validator_set
        &&& d.round_state.height == height && d.round_state.round == Round::Nil && d.round_state.step == Step::Unstarted
        &&& d.round_state.locked is None && d.round_state.valid is None && d.round_state.decision is None
        &&& forall|k: TimeoutKind| !#[trigger] d.round_state.scheduled_timeouts.has(k)
        &&& d.pending_inputs@.len() == 0
        &&& d.proposer is None && d.round_certificate is None && d.last_prevote is None && d.last_precommit is None
        &&& nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper)
        &&& forall|a: Ctx::Address| (#[trigger] d.vote_keeper.evidence.pairs(a)).len() == 0
        &&& forall|a: Ctx::Address| (#[trigger] d.proposal_keeper.evidence.pairs(a)).len() == 0
    }),
{
}

pub proof fn equation_stays<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    ensures stays::<Ctx>(d0, d1) == ({
        &&& d1.me() == d0.me()
        &&& d0.log@@.is_prefix_of(d1.log@@)
        &&& more::<Sh<Ctx>>(d0.st(), d1.st())
        &&& keeps::<Sh<Ctx>>(d0.st(), d1.st())
        &&& d1.validator_set == d0.validator_set && d1.threshold_params == d0.threshold_params && d1.ctx == d0.ctx && d1.address == d0.address
    }),
{
}

pub proof fn equation_host_due<Ctx: Context>(m: Input<Ctx>)
    ensures host_due::<Ctx>(m) == ({
        match m {
            Input::ProposeValue(r, v) => Some((r, RoundInput::ProposeValue(v))),
            Input::TimeoutElapsed(x) => match x.kind {
                TimeoutKind::Propose => Some((x.round, RoundInput::TimeoutPropose)),
                TimeoutKind::Prevote => Some((x.round, RoundInput::TimeoutPrevote)),
                TimeoutKind::Precommit => Some((x.round, RoundInput::TimeoutPrecommit)),
                _ => None,
            },
            Input::SyncDecision(p) => Some((p.round, RoundInput::ProposalAndPrecommitValue(p))),
            _ => None,
        }
    }),
{
}

pub proof fn equation_stands_for<Ctx: Context>(l: Label<Sh<Ctx>>, d: Due<Ctx>, peer: bool)
    ensures stands_for::<Ctx>(l, d, peer) == ({
        match d.1 {
            RoundInput::InvalidProposal => l matches Label::PrevoteFresh(_, ok) && !ok,
            _ => l == rule_of::<Ctx>(arbitrary(), arbitrary(), d, peer),
        }
    }),
{
}

pub proof fn equation_led<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, live: bool, who: Option<Ctx::Address>, rules: Seq<Label<Sh<Ctx>>>)
    ensures led::<Ctx>(d0, msg, live, who, rules) == ({
        let rs = told::<Ctx>(d0, msg);
        live ==> (amounts_to::<Ctx>(d0, msg) matches Some(d) ==>
            (acts::<Ctx>(rs, next_of::<Ctx>(rs, d0.address, who->Some_0, d.0, d.1)) ==> rules.len() > 0 && stands_for::<Ctx>(rules[0], d, msg is SyncDecision)))
    }),
{
    reveal(led);
}

pub proof fn equation_told<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>)
    ensures told::<Ctx>(d, msg) == ({
        match msg { Input::NewRound(_, r, _) => RoundState::<Ctx> { round: r, ..d.round_state }, _ => d.round_state }
    }),
{
}

pub proof fn equation_proposer_after<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>)
    ensures proposer_after::<Ctx>(d, msg) == ({
        match msg { Input::NewRound(_, _, p) => Some(p), _ => d.proposer }
    }),
{
}

pub proof fn equation_rule_of<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>, peer: bool)
    ensures rule_of::<Ctx>(c, s, d, peer) == ({
        match d.1 {
            RoundInput::NoInput => Label::TimeoutPropose,
            RoundInput::NewRound(q) => Label::StartRound,
            RoundInput::ProposeValue(v) => Label::ProposeValue(v),
            RoundInput::Proposal(p) => Label::PrevoteFresh(prop_v::<Ctx>(p), true),
            RoundInput::InvalidProposal => Label::PrevoteFresh(choose|p: t::Prop<Sh<Ctx>>| #[trigger] n::has_prop::<Sh<Ctx>>(c, s, p, false) && p.round == rv(d.0) && p.pol == -1, false),
            RoundInput::ProposalAndPolkaPrevious(p) => Label::PrevoteAgain(prop_v::<Ctx>(p), true),
            RoundInput::InvalidProposalAndPolkaPrevious(p) => Label::PrevoteAgain(prop_v::<Ctx>(p), false),
            RoundInput::PolkaAny => Label::AnyPrevotes,
            RoundInput::PolkaNil => Label::PolkaForNil,
            RoundInput::ProposalAndPolkaCurrent(p) => Label::PolkaForValue(prop_v::<Ctx>(p)),
            RoundInput::PrecommitAny => Label::AnyPrecommits,
            RoundInput::ProposalAndPrecommitValue(p) => if peer { Label::DecideFromPeer(prop_v::<Ctx>(p)) } else { Label::Decide(prop_v::<Ctx>(p)) },
            RoundInput::SkipRound(q) => Label::SkipTo(rv(q)),
            RoundInput::TimeoutPropose => Label::TimeoutPropose,
            RoundInput::TimeoutPrevote => Label::TimeoutPrevote,
            RoundInput::TimeoutPrecommit => Label::TimeoutPrecommit,
        }
    }),
{
}

pub proof fn equation_acts<Ctx: Context>(rs: RoundState<Ctx>, nx: Next<Ctx>)
    ensures acts::<Ctx>(rs, nx) == ({
        nx.out is Some || nx.s != rs || nx.timers != timers_v(rs.scheduled_timeouts)
    }),
{
}

pub proof fn equation_after(r: Round)
    ensures after(r) == ({
        match r { Round::Nil => Round::Some(0), Round::Some(x) => Round::Some((x + 1) as u32) }
    }),
{
}

pub proof fn equation_fresh<Ctx: Context>(s: RoundState<Ctx>, p: Proposal<Ctx>)
    ensures fresh::<Ctx>(s, p) == ({
        match s.locked {
            Some(l) => if l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },
            None => NilOrVal::Val(p.value.spec_id()),
        }
    }),
{
}

pub proof fn equation_again<Ctx: Context>(s: RoundState<Ctx>, p: Proposal<Ctx>)
    ensures again::<Ctx>(s, p) == ({
        match s.locked {
            Some(l) => if rv(l.round) <= rv(p.pol_round) || l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },
            None => NilOrVal::Val(p.value.spec_id()),
        }
    }),
{
}

pub proof fn equation_pol_ok<Ctx: Context>(s: RoundState<Ctx>, p: Proposal<Ctx>)
    ensures pol_ok::<Ctx>(s, p) == ({
        rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(s.round)
    }),
{
}

pub proof fn equation_vote_out<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, typ: VoteType, value: NilOrVal<ValueId<Ctx>>)
    ensures vote_out::<Ctx>(s, me, typ, value) == ({
        Some(RoundOutput::Vote(Vote { typ, height: s.height, round: s.round, value, validator_address: me, extension: None }))
    }),
{
}

pub proof fn equation_prop_out<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, value: Ctx::Value, pol_round: Round)
    ensures prop_out::<Ctx>(s, me, value, pol_round) == ({
        Some(RoundOutput::Proposal(Proposal { height: s.height, round: s.round, value, pol_round, validator_address: me }))
    }),
{
}

pub proof fn equation_next_of<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, proposer: Ctx::Address, input_round: Round, input: RoundInput<Ctx>)
    ensures next_of::<Ctx>(s, me, proposer, input_round, input) == ({
        let tm = timers_v(s.scheduled_timeouts);
        let ignored = Next::<Ctx> { s, timers: tm, out: None, valid: false };
        let here = s.round == input_round;
        let val = |p: Proposal<Ctx>| Some(RoundValue { value: p.value, round: s.round });
        let step = |x: Step, o: Option<RoundOutput<Ctx>>| Next::<Ctx> { s: RoundState { step: x, ..s }, timers: tm, out: o, valid: true };
        let skip = |r: Round| Next::<Ctx> { s: RoundState { step: Step::Unstarted, round: r, ..s }, timers: ISet::empty(), out: Some(RoundOutput::NewRound(r)), valid: true };
        if s.step == Step::Commit { ignored } else {
            match input {
                RoundInput::NewRound(r) => if s.step != Step::Unstarted { ignored } else {
                    let s1 = RoundState::<Ctx> { round: r, step: Step::Propose, ..s };
                    if me == proposer {
                        match s.valid {
                            Some(v) => Next { s: s1, timers: ISet::empty(), out: prop_out::<Ctx>(s1, me, v.value, v.round), valid: true },
                            None => Next { s: s1, timers: iset![Clock::Propose],
                                out: Some(RoundOutput::GetValueAndScheduleTimeout(s.height, r, Timeout { round: r, kind: TimeoutKind::Propose })), valid: true },
                        }
                    } else {
                        Next { s: s1, timers: iset![Clock::Propose], out: Some(RoundOutput::ScheduleTimeout(Timeout { round: r, kind: TimeoutKind::Propose })), valid: true }
                    }
                },
                RoundInput::ProposeValue(v) => if s.step == Step::Propose && here { step(Step::Propose, prop_out::<Ctx>(s, me, v, Round::Nil)) } else { ignored },
                RoundInput::Proposal(p) => if s.step == Step::Propose && here && p.pol_round == Round::Nil {
                    step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, fresh::<Ctx>(s, p)))
                } else { ignored },
                RoundInput::InvalidProposal => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },
                RoundInput::ProposalAndPolkaPrevious(p) => if s.step == Step::Propose && here && pol_ok::<Ctx>(s, p) {
                    step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)))
                } else { ignored },
                RoundInput::InvalidProposalAndPolkaPrevious(p) => if s.step == Step::Propose && here && pol_ok::<Ctx>(s, p) {
                    step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil))
                } else { ignored },
                RoundInput::TimeoutPropose => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },
                RoundInput::PolkaAny => if s.step == Step::Prevote && here {
                    Next { s, timers: tm.insert(Clock::Prevote),
                        out: if tm.contains(Clock::Prevote) { None } else { Some(RoundOutput::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Prevote })) }, valid: true }
                } else { ignored },
                RoundInput::PolkaNil => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },
                RoundInput::TimeoutPrevote => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },
                RoundInput::ProposalAndPolkaCurrent(p) => if s.step == Step::Prevote && here {
                    Next { s: RoundState { step: Step::Precommit, locked: val(p), valid: val(p), ..s }, timers: tm,
                        out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Val(p.value.spec_id())), valid: true }
                } else if s.step == Step::Precommit && here {
                    Next { s: RoundState { valid: val(p), ..s }, timers: tm, out: None, valid: true }
                } else { ignored },
                RoundInput::PrecommitAny => if here {
                    Next { s, timers: tm.insert(Clock::Precommit),
                        out: if tm.contains(Clock::Precommit) { None } else { Some(RoundOutput::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Precommit })) }, valid: true }
                } else { ignored },
                RoundInput::TimeoutPrecommit => if here { skip(after(s.round)) } else { ignored },
                RoundInput::SkipRound(r) => if rv(s.round) < rv(r) { skip(r) } else { ignored },
                RoundInput::ProposalAndPrecommitValue(p) => match s.decision {
                    None => Next { s: RoundState { step: Step::Commit, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers: tm,
                        out: Some(RoundOutput::Decision(s.round, p)), valid: true },
                    Some(d) => Next { s, timers: tm, out: None, valid: d.value.spec_id() == p.value.spec_id() },
                },
                RoundInput::NoInput => ignored,
            }
        }
    }),
{
}

pub proof fn equation_rank(s: Step)
    ensures rank(s) == ({
        n::rank(stepv(s))
    }),
{
}

pub proof fn equation_has_previous<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>)
    ensures has_previous::<Ctx>(vk, rs, p) == ({
        &&& rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(rs.round)
        &&& reached::<Ctx>(vk, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p)))
    }),
{
}

pub proof fn equation_first_for<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures first_for::<Ctx>(pk, r, id) == ({
        let i = place_id::<Ctx>(pk.props(r), id);
        if i >= 0 { Some(pk.props(r)[i]) } else { None }
    }),
{
}

pub proof fn equation_mux_prop<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity)
    ensures mux_prop::<Ctx>(vk, rs, p, ok) == ({
        let id = pid::<Ctx>(p);
        if rs.round == Round::Nil { None }
        else if ok != Validity::Valid {
            if rs.step != Step::Propose { None }
            else if p.pol_round == Round::Nil { Some(RoundInput::InvalidProposal) }
            else if has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::InvalidProposalAndPolkaPrevious(p)) }
            else { None }
        }
        else if rs.decision is None && (certified::<Ctx>(vk, p.round, id) || reached::<Ctx>(vk, p.round, VoteType::Precommit, NilOrVal::Val(id))) {
            Some(RoundInput::ProposalAndPrecommitValue(p))
        }
        else if rs.round != p.round { None }
        else if reached::<Ctx>(vk, p.round, VoteType::Prevote, NilOrVal::Val(id)) && rank(rs.step) >= 2 { Some(RoundInput::ProposalAndPolkaCurrent(p)) }
        else if rs.step == Step::Propose && has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::ProposalAndPolkaPrevious(p)) }
        else if p.pol_round == Round::Nil { Some(RoundInput::Proposal(p)) }
        else { None }
    }),
{
}

pub proof fn equation_mux_threshold<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, th: VKOutput<ValueId<Ctx>>, r: Round)
    ensures mux_threshold::<Ctx>(pk, rs, th, r) == ({
        match th {
            VKOutput::PolkaAny => (r, RoundInput::PolkaAny),
            VKOutput::PolkaNil => (r, RoundInput::PolkaNil),
            VKOutput::PrecommitAny => (r, RoundInput::PrecommitAny),
            VKOutput::SkipRound(q) => (r, RoundInput::SkipRound(q)),
            VKOutput::PrecommitValue(v) => match first_for::<Ctx>(pk, r, v) {
                Some((sp, Validity::Valid)) => (r, RoundInput::ProposalAndPrecommitValue(sp.message)),
                _ => if rv(r) > rv(rs.round) { (r, RoundInput::SkipRound(r)) } else { (r, RoundInput::PrecommitAny) },
            },
            VKOutput::PolkaValue(v) => match first_for::<Ctx>(pk, rs.round, v) {
                Some((sp, ok)) => {
                    let p = sp.message;
                    if p.pol_round != Round::Nil && p.pol_round == r {
                        if ok == Validity::Valid { (p.round, RoundInput::ProposalAndPolkaPrevious(p)) } else { (p.round, RoundInput::InvalidProposalAndPolkaPrevious(p)) }
                    } else if p.round == r && ok == Validity::Valid { (r, RoundInput::ProposalAndPolkaCurrent(p)) }
                    else { (r, RoundInput::PolkaAny) }
                },
                None => (r, RoundInput::PolkaAny),
            },
        }
    }),
{
}

pub proof fn equation_mux_commit<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures mux_commit::<Ctx>(pk, rs, r, id) == ({
        match first_for::<Ctx>(pk, r, id) {
            Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
            _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::PrecommitAny },
        }
    }),
{
}

pub proof fn equation_mux_polka<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures mux_polka::<Ctx>(pk, rs, r, id) == ({
        if rv(r) > rv(rs.round) { Some((r, RoundInput::SkipRound(r))) } else {
            match first_for::<Ctx>(pk, rs.round, id) {
                Some((sp, ok)) => {
                    let p = sp.message;
                    if ok == Validity::Valid {
                        if p.pol_round == r { Some((p.round, RoundInput::ProposalAndPolkaPrevious(p))) }
                        else if p.round == r { Some((p.round, RoundInput::ProposalAndPolkaCurrent(p))) }
                        else { None }
                    } else if p.pol_round == r { Some((p.round, RoundInput::InvalidProposalAndPolkaPrevious(p))) }
                    else if p.round == r { Some((r, RoundInput::PolkaAny)) }
                    else { None }
                },
                None => Some((r, RoundInput::PolkaAny)),
            }
        }
    }),
{
}

// Support and pending work, even with work left over

pub proof fn equation_decidable<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures decidable::<Ctx>(vk, r, id) == ({
        certified::<Ctx>(vk, r, id) || reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(id))
    }),
{
}

pub proof fn equation_busy<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round)
    ensures busy::<Ctx>(vk, r) == ({
        skips::<Ctx>(vk.vals(), vk.kv(r)) || exists|o: VKOutput<ValueId<Ctx>>| #[trigger] vk.said(r, o)
    }),
{
}

pub proof fn equation_w_decide<Ctx: Context>(l: Todo<Ctx>)
    ensures w_decide::<Ctx>(l) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && d.1 is ProposalAndPrecommitValue
    }),
{
}

pub proof fn equation_w_skip<Ctx: Context>(l: Todo<Ctx>, r: Round)
    ensures w_skip::<Ctx>(l, r) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || d.1 == RoundInput::<Ctx>::SkipRound(r))
    }),
{
}

pub proof fn equation_w_precommit_timer<Ctx: Context>(l: Todo<Ctx>, r: Round)
    ensures w_precommit_timer::<Ctx>(l, r) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && d.1 is PrecommitAny))
    }),
{
}

pub proof fn equation_w_prevote_timer<Ctx: Context>(l: Todo<Ctx>, r: Round)
    ensures w_prevote_timer::<Ctx>(l, r) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 is PolkaAny || d.1 is PolkaNil || d.1 is ProposalAndPolkaCurrent)))
    }),
{
}

pub proof fn equation_w_nil<Ctx: Context>(l: Todo<Ctx>, r: Round)
    ensures w_nil::<Ctx>(l, r) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 is PolkaNil || d.1 is ProposalAndPolkaCurrent)))
    }),
{
}

pub proof fn equation_w_valid<Ctx: Context>(l: Todo<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures w_valid::<Ctx>(l, r, id) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 matches RoundInput::ProposalAndPolkaCurrent(q) && pid::<Ctx>(q) == id)))
    }),
{
}

pub proof fn equation_prevotes<Ctx: Context>(rs: RoundState<Ctx>, d: Due<Ctx>)
    ensures prevotes::<Ctx>(rs, d) == ({
        d.0 == rs.round && match d.1 {
            RoundInput::Proposal(q) => q.pol_round == Round::Nil,
            RoundInput::InvalidProposal => true,
            RoundInput::ProposalAndPolkaPrevious(q) => pol_ok::<Ctx>(rs, q),
            RoundInput::InvalidProposalAndPolkaPrevious(q) => pol_ok::<Ctx>(rs, q),
            _ => false,
        }
    }),
{
}

pub proof fn equation_w_prevote<Ctx: Context>(rs: RoundState<Ctx>, l: Todo<Ctx>)
    ensures w_prevote::<Ctx>(rs, l) == ({
        exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(rs, d))
    }),
{
}

pub proof fn equation_valid_is<Ctx: Context>(rs: RoundState<Ctx>, id: ValueId<Ctx>)
    ensures valid_is::<Ctx>(rs, id) == ({
        rs.valid matches Some(v) && v.round == rs.round && v.value.spec_id() == id
    }),
{
}

pub proof fn equation_valid_first<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures valid_first::<Ctx>(pk, r, id) == ({
        first_for::<Ctx>(pk, r, id) matches Some(x) && x.1 == Validity::Valid
    }),
{
}

pub proof fn equation_stray<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures stray::<Ctx>(pk, r, id) == ({
        first_for::<Ctx>(pk, r, id) matches Some(x) && x.0.message.pol_round == r
    }),
{
}

pub proof fn equation_astray<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, r: Round)
    ensures astray::<Ctx>(vk, pk, r) == ({
        exists|id: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, r, id) && reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(id))
    }),
{
}

pub proof fn equation_votable<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, x: (SignedProposal<Ctx>, Validity))
    ensures votable::<Ctx>(vk, pk, rs, x) == ({
        let p = x.0.message;
        p.pol_round == Round::Nil || (has_previous::<Ctx>(vk, rs, p) && first_for::<Ctx>(pk, rs.round, pid::<Ctx>(p)) == Some(x))
    }),
{
}

pub proof fn equation_lacks_precommit_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>)
    ensures lacks_precommit_timer::<Ctx>(vk, rs) == ({
        rs.step != Step::Unstarted && reached_any::<Ctx>(vk, rs.round, VoteType::Precommit) && !rs.scheduled_timeouts.has(TimeoutKind::Precommit)
    }),
{
}

pub proof fn equation_lacks_prevote_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>)
    ensures lacks_prevote_timer::<Ctx>(vk, rs) == ({
        rs.step == Step::Prevote && reached_any::<Ctx>(vk, rs.round, VoteType::Prevote) && !rs.scheduled_timeouts.has(TimeoutKind::Prevote)
    }),
{
}

pub proof fn equation_lacks_nil<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>)
    ensures lacks_nil::<Ctx>(vk, rs) == ({
        rs.step == Step::Prevote && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Nil)
    }),
{
}

pub proof fn equation_lacks_valid<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, id: ValueId<Ctx>)
    ensures lacks_valid::<Ctx>(vk, pk, rs, id) == ({
        &&& rs.step == Step::Prevote || (rs.step == Step::Precommit && !valid_is::<Ctx>(rs, id))
        &&& valid_first::<Ctx>(pk, rs.round, id) && !stray::<Ctx>(pk, rs.round, id) && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(id))
    }),
{
}

pub proof fn equation_lacks_prevote<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, x: (SignedProposal<Ctx>, Validity))
    ensures lacks_prevote::<Ctx>(vk, pk, rs, x) == ({
        rs.step == Step::Propose && pk.props(rs.round).contains(x) && votable::<Ctx>(vk, pk, rs, x)
    }),
{
}

pub proof fn equation_done_decide<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_decide::<Ctx>(vk, pk, rs, l, z) == ({
        forall|r: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id)
            ==> w_decide::<Ctx>(l) || (z matches Some(p) && valid_first::<Ctx>(p.pk, r, id) && decidable::<Ctx>(p.vk, r, id) && (r == rs.round && rs.step != Step::Unstarted ==> p.in_round(rs)))
    }),
{
}

pub proof fn equation_done_skip<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_skip::<Ctx>(vk, rs, l, z) == ({
        forall|r: Round| rv(r) > rv(rs.round) && #[trigger] busy::<Ctx>(vk, r) ==> w_skip::<Ctx>(l, r) || (z matches Some(p) && busy::<Ctx>(p.vk, r))
    }),
{
}

pub proof fn equation_done_precommit_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_precommit_timer::<Ctx>(vk, rs, l, z) == ({
        lacks_precommit_timer::<Ctx>(vk, rs) ==> w_precommit_timer::<Ctx>(l, rs.round) || (z matches Some(p) && p.still(rs) && lacks_precommit_timer::<Ctx>(p.vk, p.rs))
    }),
{
}

pub proof fn equation_done_prevote_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_prevote_timer::<Ctx>(vk, pk, rs, l, z) == ({
        lacks_prevote_timer::<Ctx>(vk, rs) ==> w_prevote_timer::<Ctx>(l, rs.round) || match z {
            Some(p) => p.still(rs) && (astray::<Ctx>(vk, pk, rs.round) || (lacks_prevote_timer::<Ctx>(p.vk, p.rs) && !astray::<Ctx>(p.vk, p.pk, rs.round))),
            None => astray::<Ctx>(vk, pk, rs.round),
        }
    }),
{
}

pub proof fn equation_done_nil<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_nil::<Ctx>(vk, rs, l, z) == ({
        lacks_nil::<Ctx>(vk, rs) ==> w_nil::<Ctx>(l, rs.round) || (z matches Some(p) && p.still(rs) && lacks_nil::<Ctx>(p.vk, p.rs))
    }),
{
}

pub proof fn equation_done_valid<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_valid::<Ctx>(vk, pk, rs, l, z) == ({
        forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs, id)
            ==> w_valid::<Ctx>(l, rs.round, id) || (z matches Some(p) && p.rs.round == rs.round && lacks_valid::<Ctx>(p.vk, p.pk, p.rs, id))
    }),
{
}

pub proof fn equation_done_prevote<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures done_prevote::<Ctx>(vk, pk, rs, l, z) == ({
        forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs, x)
            ==> w_prevote::<Ctx>(rs, l) || (z matches Some(p) && p.still(rs) && lacks_prevote::<Ctx>(p.vk, p.pk, p.rs, x))
    }),
{
}

pub proof fn equation_settled_but<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    ensures settled_but::<Ctx>(vk, pk, rs, l, z) == ({
        rs.step != Step::Commit ==> {
            &&& done_decide::<Ctx>(vk, pk, rs, l, z)
            &&& done_skip::<Ctx>(vk, rs, l, z)
            &&& done_precommit_timer::<Ctx>(vk, rs, l, z)
            &&& done_prevote_timer::<Ctx>(vk, pk, rs, l, z)
            &&& done_nil::<Ctx>(vk, rs, l, z)
            &&& done_valid::<Ctx>(vk, pk, rs, l, z)
            &&& done_prevote::<Ctx>(vk, pk, rs, l, z)
        }
    }),
{
    reveal(settled_but);
}

pub proof fn equation_spoken<Ctx: Context>(vk: VoteKeeper<Ctx>)
    ensures spoken::<Ctx>(vk) == ({
        forall|r: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk.said(r, o) ==> holds::<Ctx>(vk, r, o)
    }),
{
}

pub proof fn equation_holds<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, o: VKOutput<ValueId<Ctx>>)
    ensures holds::<Ctx>(vk, r, o) == ({
        match o {
            VKOutput::PolkaAny => reached_any::<Ctx>(vk, r, VoteType::Prevote),
            VKOutput::PolkaNil => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil),
            VKOutput::PolkaValue(v) => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(v)),
            VKOutput::PrecommitAny => reached_any::<Ctx>(vk, r, VoteType::Precommit),
            VKOutput::PrecommitValue(v) => reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(v)),
            VKOutput::SkipRound(q) => q == r && skips::<Ctx>(vk.vals(), vk.kv(r)),
        }
    }),
{
}

pub proof fn equation_still<Ctx: Context>(p: Past<Ctx>, rs: RoundState<Ctx>)
    ensures p.still(rs) == ({
        p.rs.round == rs.round && p.rs.step == rs.step
    }),
{
}

pub proof fn equation_in_round<Ctx: Context>(p: Past<Ctx>, rs: RoundState<Ctx>)
    ensures p.in_round(rs) == ({
        p.rs.round == rs.round && p.rs.step != Step::Unstarted
    }),
{
}

// The physical keeper views without a well-formedness premise

pub proof fn equation_vals<Ctx: Context>(k: VoteKeeper<Ctx>)
    ensures k.vals() == ({
        powers(k.validator_set.vals())
    }),
{
}

pub proof fn equation_kv<Ctx: Context>(k: VoteKeeper<Ctx>, r: Round)
    ensures k.kv(r) == ({
        match k.per_round.spec_get(r) { Some(p) => p.received_votes@, None => Seq::empty() }
    }),
{
}

pub proof fn equation_said<Ctx: Context>(k: VoteKeeper<Ctx>, r: Round, o: VKOutput<ValueId<Ctx>>)
    ensures k.said(r, o) == ({
        match k.per_round.spec_get(r) { Some(p) => p.emitted_outputs.has(o), None => false }
    }),
{
}

pub proof fn equation_polka<Ctx: Context>(k: VoteKeeper<Ctx>, r: Round)
    ensures k.polka(r) == ({
        match k.per_round.spec_get(r) { Some(p) => p.polka_certificate, None => None }
    }),
{
}

pub proof fn equation_props<Ctx: Context>(k: ProposalKeeper<Ctx>, r: Round)
    ensures k.props(r) == ({
        match k.per_round.spec_get(r) { Some(p) => p.proposals@, None => Seq::empty() }
    }),
{
}

pub proof fn equation_proposal_pairs<Ctx: Context>(e: EvidenceMap<Ctx>, a: Ctx::Address)
    ensures e.pairs(a) == ({
        match e.map.spec_get(a) { Some(v) => v@, None => Seq::empty() }
    }),
{
}

pub proof fn equation_vote_pairs<Ctx: Context>(e: VoteEvidenceMap<Ctx>, a: Ctx::Address)
    ensures e.pairs(a) == ({
        match e.map.spec_get(a) { Some(v) => v@, None => Seq::empty() }
    }),
{
}

// Eligibility, evidence and vote counts

pub proof fn equation_evidence_given<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, g: Given<Ctx>)
    ensures evidence_given::<Ctx>(vk, pk, g) == ({
        &&& forall|a: Ctx::Address, i: int| 0 <= i < vk.evidence.pairs(a).len() ==> {
            let x = #[trigger] vk.evidence.pairs(a)[i];
            (g.votes.contains(x.0) || g.compared.contains(x.0)) && (g.votes.contains(x.1) || g.compared.contains(x.1)) && equivocates::<Ctx>(x, a)
        }
        &&& forall|a: Ctx::Address, i: int| 0 <= i < pk.evidence.pairs(a).len() ==> {
            let x = #[trigger] pk.evidence.pairs(a)[i];
            (g.recorded.contains(x.0) && g.recorded.contains(x.1)) || (g.proposals.contains(x.0) && g.proposals.contains(x.1) && proposed_twice::<Ctx>(x, a))
        }
    }),
{
}

pub proof fn equation_log_grows<Ctx: Context>(a: Machine<Ctx>, b: Machine<Ctx>)
    ensures log_grows::<Ctx>(a, b) == ({
        a.driver.log@@.is_prefix_of(b.driver.log@@)
    }),
{
}

pub proof fn equation_threshold_of<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>)
    ensures threshold_of::<Ctx>(vals, kv, k, id) == ({
        if two_thirds(vals, tally::<Ctx>(vals, kv, k, id)) {
            match id { NilOrVal::Val(v) => Threshold::Value(v), NilOrVal::Nil => Threshold::Nil }
        } else if two_thirds(vals, tally_any::<Ctx>(vals, kv, k)) { Threshold::Any } else { Threshold::Unreached }
    }),
{
}

pub proof fn equation_output_of<Id>(k: VoteType, th: Threshold<Id>, future_round: Option<Round>)
    ensures output_of::<Id>(k, th, future_round) == ({
        match (future_round, k, th) {
            (_, VoteType::Precommit, Threshold::Value(v)) => Some(VKOutput::PrecommitValue(v)),
            (Some(r), _, _) => Some(VKOutput::SkipRound(r)),
            (None, _, Threshold::Unreached) => None,
            (None, VoteType::Prevote, Threshold::Any) => Some(VKOutput::PolkaAny),
            (None, VoteType::Prevote, Threshold::Nil) => Some(VKOutput::PolkaNil),
            (None, VoteType::Prevote, Threshold::Value(v)) => Some(VKOutput::PolkaValue(v)),
            (None, VoteType::Precommit, _) => Some(VKOutput::PrecommitAny),
        }
    }),
{
}

pub proof fn equation_signal<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, v: SignedVote<Ctx>, now: Round)
    ensures signal::<Ctx>(c, ms, v, now) == ({
        let r = v.message.round;
        let prev = votes_of::<Ctx>(c, ms, r);
        if !eligible::<Ctx>(c, Input::Vote(v)) || conflicts::<Ctx>(prev, v) { None } else {
            let vs = added::<Ctx>(prev, v, false);
            let th = threshold_of::<Ctx>(c.vals, vs, v.message.typ, v.message.value);
            output_of(v.message.typ, th, if rv(now) < rv(r) && skips::<Ctx>(c.vals, vs) { Some(r) } else { None })
        }
    }),
{
}

pub proof fn equation_counted_from_inputs<Ctx: Context>(m: Machine<Ctx>)
    ensures counted_from_inputs::<Ctx>(m) == ({
        let r = m.run@;
        forall|x: int| 0 <= x < r.calls.len() ==> counted_prefix::<Ctx>(m, x, #[trigger] r.calls[x])
    }),
{
}

pub proof fn equation_counted_prefix<Ctx: Context>(m: Machine<Ctx>, x: int, k: Call<Ctx>)
    ensures counted_prefix::<Ctx>(m, x, k) == ({
        let r = m.run@;
        let ms = inputs::<Ctx>(r.calls.take(x));
        &&& ms.len() <= m.given@@.len()
        &&& ms == m.given@@.take(ms.len() as int)
        &&& counted::<Ctx>(r.at[0].me(), m.given@@.take(ms.len() as int), r.at[x], k)
    }),
{
}

// Helpers also expanded inside compound guarantees

pub proof fn equation_polka_vote<Ctx: Context>(h: Ctx::Height, r: Round, id: ValueId<Ctx>, s: PolkaSignature<Ctx>)
    ensures polka_vote::<Ctx>(h, r, id, s) == ({
        SignedMessage {
            message: Vote { typ: VoteType::Prevote, height: h, round: r, value: NilOrVal::Val(id), validator_address: s.address, extension: None },
            signature: s.signature,
        }
    }),
{
}

pub proof fn equation_input_of<Ctx: Context>(k: Call<Ctx>)
    ensures input_of::<Ctx>(k) == ({
        match k { Call::Process(m, _) => seq![m], _ => Seq::empty() }
    }),
{
}

pub proof fn equation_called<Ctx: Context>(a: Machine<Ctx>, k: Call<Ctx>, b: Machine<Ctx>)
    ensures called::<Ctx>(a, k, b) == ({
        &&& b.ok()
        &&& did::<Ctx>(a.driver, k, b.driver)
        &&& b.run@ == a.run@.then(k, b.driver)
    }),
{
}

pub proof fn equation_then<Ctx: Context>(r: Run<Ctx>, k: Call<Ctx>, d: Driver<Ctx>)
    ensures r.then(k, d) == ({
        Run { at: r.at.push(d), calls: r.calls.push(k) }
    }),
{
}

pub proof fn equation_same_at<Ctx: Context>(a: RoundValue<Ctx::Value>, b: RoundValue<Ctx::Value>)
    ensures same_at::<Ctx>(a, b) == ({
        a.round == b.round && a.value.spec_id() == b.value.spec_id()
    }),
{
}

pub proof fn equation_polka_poured<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, r: Round, vs: Seq<SignedVote<Ctx>>, c0: Option<PolkaCertificate<Ctx>>, c1: Option<PolkaCertificate<Ctx>>)
    ensures polka_poured::<Ctx>(vals, kv, r, vs, c0, c1) == ({
        if c0 is Some { c1 == c0 } else {
            match completes::<Ctx>(vals, kv, vs) {
                Some((v, k)) => c1 matches Some(c) && polka_made::<Ctx>(c, k, v.message.height, r, v.message.value),
                None => c1 is None,
            }
        }
    }),
{
}

pub proof fn equation_belongs<Ctx: Context>(ty: RoundCertificateType, v: SignedVote<Ctx>)
    ensures belongs::<Ctx>(ty, v) == ({
        ty == RoundCertificateType::Precommit ==> v.message.typ == VoteType::Precommit
    }),
{
}

pub proof fn equation_of_votes<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, kv: Seq<SignedVote<Ctx>>)
    ensures of_votes::<Ctx>(e, h, enter, r, ty, kv) == ({
        e matches Some(y) && {
            let gs = y.certificate.round_signatures@;
            &&& y.enter_round == enter && y.certificate.height == h && y.certificate.round == r && y.certificate.cert_type == ty
            &&& forall|i: int| 0 <= i < gs.len() ==> exists|j: int| 0 <= j < kv.len() && #[trigger] gs[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j])
            &&& forall|i: int, j: int| 0 <= i < j < gs.len() ==> (#[trigger] gs[i]).address != (#[trigger] gs[j]).address
            &&& forall|j: int| 0 <= j < kv.len() && belongs::<Ctx>(ty, #[trigger] kv[j]) ==> round_signers::<Ctx>(y.certificate)(kv[j].message.validator_address)
        }
    }),
{
}

pub proof fn equation_commit_sigs<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>)
    ensures commit_sigs::<Ctx>(x) == ({
        x.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: s.signature })
    }),
{
}

pub proof fn equation_polka_sigs<Ctx: Context>(x: PolkaCertificate<Ctx>)
    ensures polka_sigs::<Ctx>(x) == ({
        x.polka_signatures@.map_values(|s: PolkaSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Prevote, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: s.signature })
    }),
{
}

pub proof fn equation_ready_for_vote<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>)
    ensures ready_for_vote::<Ctx>(vk, rs, p) == ({
        p.pol_round == Round::Nil || has_previous::<Ctx>(vk, rs, p)
    }),
{
}

pub proof fn equation_timely<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    ensures timely::<Ctx>(d0, d1) == ({
        let r = d0.round_state.round;
        d1.round_state.round == r && d1.round_state.step != Step::Commit && !reached_any::<Ctx>(d0.vote_keeper, r, VoteType::Precommit) && reached_any::<Ctx>(d1.vote_keeper, r, VoteType::Precommit)
            ==> d1.round_state.scheduled_timeouts.has(TimeoutKind::Precommit)
    }),
{
}

pub proof fn equation_heeded<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>)
    ensures heeded::<Ctx>(d0, msg, d1) == ({
        match msg {
            Input::Proposal(p, _) => p.message.round == d0.round_state.round && d0.round_state.step == Step::Propose && ready_for_vote::<Ctx>(d0.vote_keeper, d0.round_state, p.message)
                ==> d1.round_state.step != Step::Propose,
            _ => true,
        }
    }),
{
}

pub proof fn equation_leaves<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    ensures leaves::<Ctx>(d0, d1) == ({
        d1.live() && no_split::<Sh<Ctx>>(d1.me(), d1.st()) ==> settled_but::<Ctx>(d1.vote_keeper, d1.proposal_keeper, d1.round_state, ISet::empty(), Some(d0.past()))
    }),
{
}

pub proof fn equation_restamped<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    ensures restamped::<Ctx>(d0, d1) == ({
        d1.round_certificate == d0.round_certificate || (d1.round_certificate matches Some(e) && rv(e.enter_round) > rv(d0.round_state.round))
    }),
{
}

pub proof fn equation_idle<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>)
    ensures idle::<Ctx>(d0, msg, d1) == ({
        d1.round_state == told::<Ctx>(d0, msg) && d1.handed() == d0.handed() && d1.followed() == d0.followed() + received::<Ctx>(msg)
    }),
{
}

pub proof fn equation_has_messages<Ctx: Context>(p: Seq<DoubleProposal<Ctx>>, a: Proposal<Ctx>, b: Proposal<Ctx>)
    ensures has_messages::<Ctx>(p, a, b) == ({
        exists|i: int| 0 <= i < p.len() && (((#[trigger] p[i]).0.message == a && p[i].1.message == b) || (p[i].0.message == b && p[i].1.message == a))
    }),
{
}

pub proof fn equation_has_pair<Ctx: Context>(p: Seq<DoubleVote<Ctx>>, a: SignedVote<Ctx>, b: SignedVote<Ctx>, t: DoubleVote<Ctx>)
    ensures
        same_vote(a, b) == (a.signature == b.signature && a.message.typ == b.message.typ && a.message.height == b.message.height
            && a.message.round == b.message.round && a.message.value == b.message.value && a.message.validator_address == b.message.validator_address),
        same_pair(t, a, b) == ((same_vote(t.0, a) && same_vote(t.1, b)) || (same_vote(t.0, b) && same_vote(t.1, a))),
        has_pair(p, a, b) == exists|j: int| 0 <= j < p.len() && same_pair(#[trigger] p[j], a, b),
{
}

pub proof fn equation_conflicts<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>)
    ensures conflicts::<Ctx>(kv, v) == ({
        let i = idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
        i >= 0 && kv[i].message.value != v.message.value
    }),
{
}

pub proof fn equation_added<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, over: bool)
    ensures added::<Ctx>(kv, v, over) == ({
        let i = idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
        if i < 0 { kv.push(v) }
        else if kv[i].message.value != v.message.value { if over { kv.update(i, v) } else { kv } }
        else if kv[i].message.extension is None && v.message.extension is Some { kv.update(i, v) }
        else { kv }
    }),
{
}

pub proof fn equation_brought_at<Ctx: Context>(r: Run<Ctx>, i: int)
    ensures brought_at::<Ctx>(r, i) == ({
        brings::<Ctx>(r.at[0].me(), r.calls[i])
    }),
{
}

pub proof fn equation_votes_given<Ctx: Context>(vk: VoteKeeper<Ctx>, g: Given<Ctx>)
    ensures votes_given::<Ctx>(vk, g) == ({
        forall|r: Round, i: int| 0 <= i < vk.kv(r).len() ==> g.votes.contains(#[trigger] vk.kv(r)[i])
    }),
{
}

pub proof fn equation_commits_given<Ctx: Context>(vk: VoteKeeper<Ctx>, g: Given<Ctx>)
    ensures commits_given::<Ctx>(vk, g) == ({
        forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) matches Some(x) ==> x.round == r && g.commits.contains(x)
    }),
{
}

pub proof fn equation_proposals_given<Ctx: Context>(pk: ProposalKeeper<Ctx>, g: Given<Ctx>)
    ensures proposals_given::<Ctx>(pk, g) == ({
        forall|r: Round, i: int| 0 <= i < pk.props(r).len() ==> g.proposals.contains((#[trigger] pk.props(r)[i]).0)
    }),
{
}

pub proof fn equation_signed_vote<Ctx: Context>(g: Given<Ctx>, k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, sig: Ctx::Signature)
    ensures signed_vote::<Ctx>(g, k, h, r, id, a, sig) == ({
        exists|v: SignedVote<Ctx>| #[trigger] g.votes.contains(v) && v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id
            && v.message.validator_address == a && v.signature == sig
    }),
{
}

pub proof fn equation_polka_given<Ctx: Context>(c: PolkaCertificate<Ctx>, h: Ctx::Height, r: Round, vals: Seq<(Ctx::Address, nat)>, g: Given<Ctx>)
    ensures polka_given::<Ctx>(c, h, r, vals, g) == ({
        let ss = c.polka_signatures@;
        &&& c.height == h && c.round == r && quorum(vals, polka_signers::<Ctx>(c))
        &&& forall|i: int, j: int| 0 <= i < j < ss.len() ==> (#[trigger] ss[i]).address != (#[trigger] ss[j]).address
        &&& forall|i: int| 0 <= i < ss.len() ==> signed_vote::<Ctx>(g, VoteType::Prevote, h, r, NilOrVal::Val(c.value_id), (#[trigger] ss[i]).address, ss[i].signature)
    }),
{
}

pub proof fn equation_round_given<Ctx: Context>(e: EnterRoundCertificate<Ctx>, h: Ctx::Height, g: Given<Ctx>)
    ensures round_given::<Ctx>(e, h, g) == ({
        let ss = e.certificate.round_signatures@;
        &&& e.certificate.height == h
        &&& forall|i: int| 0 <= i < ss.len() ==> signed_vote::<Ctx>(g, (#[trigger] ss[i]).vote_type, h, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature)
    }),
{
}

pub proof fn equation_shows_given<Ctx: Context>(d: Driver<Ctx>, g: Given<Ctx>)
    ensures shows_given::<Ctx>(d, g) == ({
        let (vk, pk, h) = (d.vote_keeper, d.proposal_keeper, d.round_state.height);
        &&& votes_given::<Ctx>(vk, g) && commits_given::<Ctx>(vk, g) && proposals_given::<Ctx>(pk, g) && evidence_given::<Ctx>(vk, pk, g)
        &&& forall|r: Round| (#[trigger] vk.polka(r)) matches Some(c) ==> polka_given::<Ctx>(c, h, r, vk.vals(), g)
        &&& d.round_certificate matches Some(e) ==> round_given::<Ctx>(e, h, g)
    }),
{
}

pub proof fn equation_shows_only_given<Ctx: Context>(m: Machine<Ctx>)
    ensures shows_only_given::<Ctx>(m) == ({
        shows_given::<Ctx>(m.driver, given_by::<Ctx>(m.run@, m.run@.calls.len() as int))
    }),
{
}

pub proof fn equation_holds_given<Ctx: Context>(d: Driver<Ctx>, ms: Seq<Input<Ctx>>)
    ensures holds_given::<Ctx>(d, ms) == ({
        &&& forall|q: Round| #[trigger] d.vote_keeper.kv(q) == votes_of::<Ctx>(d.me(), ms, q)
        &&& forall|q: Round| #[trigger] d.proposal_keeper.props(q) == proposals_of::<Ctx>(d.me(), ms, q)
        &&& forall|q: Round| #[trigger] d.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(d.me(), ms, q)
    }),
{
}

pub proof fn equation_remembers_all<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>)
    ensures remembers_all::<Ctx>(a, k, b) == ({
        &&& forall|q: Round| (#[trigger] a.vote_keeper.polka(q)) is Some ==> b.vote_keeper.polka(q) == a.vote_keeper.polka(q)
        &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] a.vote_keeper.said(q, o) ==> b.vote_keeper.said(q, o)
        &&& !(k is TakeVoteEvidence) ==> forall|x: Ctx::Address| (#[trigger] a.vote_keeper.evidence.pairs(x)).is_prefix_of(b.vote_keeper.evidence.pairs(x))
        &&& !(k is TakeProposalEvidence) ==> forall|x: Ctx::Address| (#[trigger] a.proposal_keeper.evidence.pairs(x)).is_prefix_of(b.proposal_keeper.evidence.pairs(x))
    }),
{
}

// Independent reference equations

pub proof fn equation_unique_ids<Ctx: Context>()
    ensures unique_ids::<Ctx>() == ({
        forall|a: Ctx::Value, b: Ctx::Value| #[trigger] a.spec_id() == #[trigger] b.spec_id() ==> a == b
    }),
{
}

pub proof fn equation_agree_values<Ctx: Context>(ms: Seq<Machine<Ctx>>)
    ensures agree_values::<Ctx>(ms) == ({
        &&& forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len()
            && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
            ==> ms[i].driver.round_state.decision->Some_0.value == ms[j].driver.round_state.decision->Some_0.value
        &&& forall|i: int| 0 <= i < ms.len() ==> announced::<Ctx>(#[trigger] ms[i])
    }),
{
}

pub proof fn equation_ref_reached<Ctx: Context>(b: Book<Ctx>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>)
    ensures ref_reached::<Ctx>(b, r, k, id) == ({
        two_thirds(b.vals, tally::<Ctx>(b.vals, (b.votes)(r), k, id))
    }),
{
}

pub proof fn equation_ref_reached_any<Ctx: Context>(b: Book<Ctx>, r: Round, k: VoteType)
    ensures ref_reached_any::<Ctx>(b, r, k) == ({
        two_thirds(b.vals, tally_any::<Ctx>(b.vals, (b.votes)(r), k))
    }),
{
}

pub proof fn equation_ref_certified<Ctx: Context>(b: Book<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures ref_certified::<Ctx>(b, r, id) == ({
        (b.commit)(r) matches Some(c) && c.value_id == id
    }),
{
}

pub proof fn equation_ref_first_for<Ctx: Context>(b: Book<Ctx>, r: Round, id: ValueId<Ctx>)
    ensures ref_first_for::<Ctx>(b, r, id) == ({
        let i = place_id::<Ctx>((b.props)(r), id);
        if i >= 0 { Some((b.props)(r)[i]) } else { None }
    }),
{
}

pub proof fn equation_ref_has_previous<Ctx: Context>(b: Book<Ctx>, rs: Position, p: Proposal<Ctx>)
    ensures ref_has_previous::<Ctx>(b, rs, p) == ({
        &&& rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(rs.round)
        &&& ref_reached::<Ctx>(b, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p)))
    }),
{
}

pub proof fn equation_ref_mux_prop<Ctx: Context>(b: Book<Ctx>, rs: Position, p: Proposal<Ctx>, ok: Validity)
    ensures ref_mux_prop::<Ctx>(b, rs, p, ok) == ({
        let id = pid::<Ctx>(p);
        if rs.round == Round::Nil { None }
        else if ok != Validity::Valid {
            if rs.step != Step::Propose { None }
            else if p.pol_round == Round::Nil { Some(RoundInput::InvalidProposal) }
            else if ref_has_previous::<Ctx>(b, rs, p) { Some(RoundInput::InvalidProposalAndPolkaPrevious(p)) }
            else { None }
        }
        else if !rs.decided && (ref_certified::<Ctx>(b, p.round, id) || ref_reached::<Ctx>(b, p.round, VoteType::Precommit, NilOrVal::Val(id))) {
            Some(RoundInput::ProposalAndPrecommitValue(p))
        }
        else if rs.round != p.round { None }
        else if ref_reached::<Ctx>(b, p.round, VoteType::Prevote, NilOrVal::Val(id)) && rank(rs.step) >= 2 { Some(RoundInput::ProposalAndPolkaCurrent(p)) }
        else if rs.step == Step::Propose && ref_has_previous::<Ctx>(b, rs, p) { Some(RoundInput::ProposalAndPolkaPrevious(p)) }
        else if p.pol_round == Round::Nil { Some(RoundInput::Proposal(p)) }
        else { None }
    }),
{
}

pub proof fn equation_ref_mux_threshold<Ctx: Context>(b: Book<Ctx>, rs: Position, th: VKOutput<ValueId<Ctx>>, r: Round)
    ensures ref_mux_threshold::<Ctx>(b, rs, th, r) == ({
        match th {
            VKOutput::PolkaAny => (r, RoundInput::PolkaAny),
            VKOutput::PolkaNil => (r, RoundInput::PolkaNil),
            VKOutput::PrecommitAny => (r, RoundInput::PrecommitAny),
            VKOutput::SkipRound(q) => (r, RoundInput::SkipRound(q)),
            VKOutput::PrecommitValue(v) => match ref_first_for::<Ctx>(b, r, v) {
                Some((sp, Validity::Valid)) => (r, RoundInput::ProposalAndPrecommitValue(sp.message)),
                _ => if rv(r) > rv(rs.round) { (r, RoundInput::SkipRound(r)) } else { (r, RoundInput::PrecommitAny) },
            },
            VKOutput::PolkaValue(v) => match ref_first_for::<Ctx>(b, rs.round, v) {
                Some((sp, ok)) => {
                    let p = sp.message;
                    if p.pol_round != Round::Nil && p.pol_round == r {
                        if ok == Validity::Valid { (p.round, RoundInput::ProposalAndPolkaPrevious(p)) } else { (p.round, RoundInput::InvalidProposalAndPolkaPrevious(p)) }
                    } else if p.round == r && ok == Validity::Valid { (r, RoundInput::ProposalAndPolkaCurrent(p)) }
                    else { (r, RoundInput::PolkaAny) }
                },
                None => (r, RoundInput::PolkaAny),
            },
        }
    }),
{
}

pub proof fn equation_ref_mux_commit<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, id: ValueId<Ctx>)
    ensures ref_mux_commit::<Ctx>(b, rs, r, id) == ({
        match ref_first_for::<Ctx>(b, r, id) {
            Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
            _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::PrecommitAny },
        }
    }),
{
}

pub proof fn equation_ref_mux_polka<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, id: ValueId<Ctx>)
    ensures ref_mux_polka::<Ctx>(b, rs, r, id) == ({
        if rv(r) > rv(rs.round) { Some((r, RoundInput::SkipRound(r))) } else {
            match ref_first_for::<Ctx>(b, rs.round, id) {
                Some((sp, ok)) => {
                    let p = sp.message;
                    if ok == Validity::Valid {
                        if p.pol_round == r { Some((p.round, RoundInput::ProposalAndPolkaPrevious(p))) }
                        else if p.round == r { Some((p.round, RoundInput::ProposalAndPolkaCurrent(p))) }
                        else { None }
                    } else if p.pol_round == r { Some((p.round, RoundInput::InvalidProposalAndPolkaPrevious(p))) }
                    else if p.round == r { Some((r, RoundInput::PolkaAny)) }
                    else { None }
                },
                None => Some((r, RoundInput::PolkaAny)),
            }
        }
    }),
{
}

pub proof fn equation_ref_mux_each<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, x: (SignedProposal<Ctx>, Validity))
    ensures ref_mux_each::<Ctx>(b, rs, r, x) == ({
        let p = x.0.message;
        match rs.step {
            Step::Propose => match ref_mux_prop::<Ctx>(b, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },
            Step::Prevote => if ref_reached::<Ctx>(b, r, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))) {
                Some(ref_mux_threshold::<Ctx>(b, rs, VKOutput::PolkaValue(pid::<Ctx>(p)), r))
            } else { None },
            _ => None,
        }
    }),
{
}

pub proof fn equation_ref_mux_all<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, ps: Props<Ctx>)
    ensures ref_mux_all::<Ctx>(b, rs, r, ps) == ({
        if ps.len() == 0 { Seq::empty() } else {
            let d = ref_mux_all::<Ctx>(b, rs, r, ps.drop_last());
            match ref_mux_each::<Ctx>(b, rs, r, ps.last()) { Some(x) => d.push(x), None => d }
        }
    }),
{
}

pub proof fn equation_ref_non_value<Ctx: Context>(b: Book<Ctx>, r: Round)
    ensures ref_non_value::<Ctx>(b, r) == ({
        let a = if ref_reached::<Ctx>(b, r, VoteType::Prevote, NilOrVal::Nil) { seq![VKOutput::<ValueId<Ctx>>::PolkaNil] }
            else if ref_reached_any::<Ctx>(b, r, VoteType::Prevote) { seq![VKOutput::<ValueId<Ctx>>::PolkaAny] }
            else { Seq::empty() };
        if ref_reached_any::<Ctx>(b, r, VoteType::Precommit) { a.push(VKOutput::PrecommitAny) } else { a }
    }),
{
}

pub proof fn equation_ref_mux_step<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round)
    ensures ref_mux_step::<Ctx>(b, rs, r) == ({
        ref_mux_all::<Ctx>(b, rs, r, (b.props)(r)) + ref_non_value::<Ctx>(b, r).map_values(|th: VKOutput<ValueId<Ctx>>| ref_mux_threshold::<Ctx>(b, rs, th, r))
    }),
{
}

pub proof fn equation_advance<Ctx: Context>(s: Position, d: Due<Ctx>)
    ensures advance::<Ctx>(s, d) == ({
        let here = s.round == d.0;
        let proposing = here && s.step == Step::Propose;
        let voting = here && s.step == Step::Prevote;
        if s.step == Step::Commit { s } else {
            match d.1 {
                RoundInput::NewRound(r) if s.step == Step::Unstarted => Position { round: r, step: Step::Propose, ..s },
                RoundInput::Proposal(p) if proposing && p.pol_round == Round::Nil => Position { step: Step::Prevote, ..s },
                RoundInput::InvalidProposal if proposing => Position { step: Step::Prevote, ..s },
                RoundInput::TimeoutPropose if proposing => Position { step: Step::Prevote, ..s },
                RoundInput::ProposalAndPolkaPrevious(p)
                    if proposing && 0 <= rv(p.pol_round) < rv(s.round) => Position { step: Step::Prevote, ..s },
                RoundInput::InvalidProposalAndPolkaPrevious(p)
                    if proposing && 0 <= rv(p.pol_round) < rv(s.round) => Position { step: Step::Prevote, ..s },
                RoundInput::PolkaNil if voting => Position { step: Step::Precommit, ..s },
                RoundInput::TimeoutPrevote if voting => Position { step: Step::Precommit, ..s },
                RoundInput::ProposalAndPolkaCurrent(_) if voting =>
                    Position { step: Step::Precommit, ..s },
                RoundInput::TimeoutPrecommit if here => Position { round: after(s.round), step: Step::Unstarted, ..s },
                RoundInput::SkipRound(r) if rv(s.round) < rv(r) => Position { round: r, step: Step::Unstarted, ..s },
                RoundInput::ProposalAndPrecommitValue(_) if !s.decided => Position { step: Step::Commit, decided: true, ..s },
                _ => s,
            }
        }
    }),
{
}

pub proof fn equation_feed_one<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>, d: Due<Ctx>)
    ensures feed_one::<Ctx>(b, w, d) == ({
        let next = advance::<Ctx>(w.0, d);
        let pending = if next.step != w.0.step && next.step != Step::Unstarted {
            ref_mux_step::<Ctx>(b, next, d.0)
        } else { w.1 };
        (next, pending)
    }),
{
}

pub proof fn equation_batch<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>, rest: Seq<Due<Ctx>>)
    ensures batch::<Ctx>(b, w, rest) == ({
        if rest.len() == 0 { w } else { batch::<Ctx>(b, feed_one::<Ctx>(b, w, rest[0]), rest.skip(1)) }
    }),
{
}

pub proof fn equation_finish<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>)
    ensures finish::<Ctx>(b, w) == ({
        if w.1.len() == 0 { w.0 } else {
            let next = batch::<Ctx>(b, (w.0, Seq::empty()), w.1);
            if rank(next.0.step) > rank(w.0.step) { finish::<Ctx>(b, next) } else { next.0 }
        }
    }),
{
}

pub proof fn equation_starting<Ctx: Context>(b: Book<Ctx>, s: Position, live: bool, due: Option<Due<Ctx>>)
    ensures starting::<Ctx>(b, s, live, due) == ({
        let w = (s, Seq::<Due<Ctx>>::empty());
        match due { Some(d) if live => feed_one::<Ctx>(b, w, d), _ => w }
    }),
{
}

pub proof fn equation_position<Ctx: Context>(s: RoundState<Ctx>)
    ensures position::<Ctx>(s) == ({
        Position { round: s.round, step: s.step, decided: s.decision is Some }
    }),
{
}

pub proof fn equation_contents<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>)
    ensures contents::<Ctx>(vk, pk) == ({
        Book { vals: vk.vals(), votes: |q: Round| vk.kv(q), props: |q: Round| pk.props(q), commit: |q: Round| vk.commit_certificates.spec_get(q) }
    }),
{
}

pub proof fn equation_books<Ctx: Context>(d: Driver<Ctx>)
    ensures books::<Ctx>(d) == ({
        contents::<Ctx>(d.vote_keeper, d.proposal_keeper)
    }),
{
}

pub proof fn equation_work<Ctx: Context>(d: Driver<Ctx>)
    ensures work::<Ctx>(d) == ({
        (position::<Ctx>(d.round_state), d.pending_inputs@)
    }),
{
}

pub proof fn equation_initial_work<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, d: Driver<Ctx>)
    ensures initial_work::<Ctx>(a, m, d) == ({
        starting::<Ctx>(books::<Ctx>(d), position::<Ctx>(told::<Ctx>(a, m)), d.live(), amounts_to::<Ctx>(a, m))
    }),
{
}

pub proof fn equation_target<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, d: Driver<Ctx>)
    ensures target::<Ctx>(a, m, d) == ({
        finish::<Ctx>(books::<Ctx>(d), initial_work::<Ctx>(a, m, d))
    }),
{
}

pub proof fn equation_tables<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>)
    ensures tables::<Ctx>(c, ms) == ({
        Book { vals: c.vals, votes: |q: Round| votes_of::<Ctx>(c, ms, q),
            props: |q: Round| proposals_of::<Ctx>(c, ms, q), commit: |q: Round| commit_of::<Ctx>(c, ms, q) }
    }),
{
}

pub proof fn equation_reject<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, m: Input<Ctx>)
    ensures reject::<Ctx>(c, ms, m) == ({
        let h = c.height;
        match m {
            Input::Proposal(p, _) if p.message.height != h => Some(Error::InvalidProposalHeight { proposal_height: p.message.height, consensus_height: h }),
            Input::Vote(v) if v.message.height != h => Some(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: h }),
            Input::Vote(v) if !member(c.vals, v.message.validator_address) => Some(Error::ValidatorNotFound(v.message.validator_address)),
            Input::CommitCertificate(x) if x.height != h => Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }),
            Input::PolkaCertificate(x) if x.height != h => Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }),
            Input::SyncDecision(p) if !(commit_of::<Ctx>(c, ms, p.round) matches Some(x) && x.value_id == pid::<Ctx>(p)) =>
                Some(Error::CertificateNotFound { round: p.round, value_id: pid::<Ctx>(p) }),
            _ => None,
        }
    }),
{
}

pub proof fn equation_reports<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, now: Round, q: Round, o: VKOutput<ValueId<Ctx>>)
    ensures reports::<Ctx>(c, ms, m, now, q, o) == ({
        match m {
            Input::Vote(v) => q == v.message.round && signal::<Ctx>(c, ms, v, now) == Some(o),
            Input::CommitCertificate(x) => q == x.round && pour_said::<Ctx>(c.vals, votes_of::<Ctx>(c, ms, q), x.spec_votes(), now, o),
            Input::PolkaCertificate(x) => q == x.round && pour_said::<Ctx>(c.vals, votes_of::<Ctx>(c, ms, q), x.spec_votes(), now, o),
            _ => false,
        }
    }),
{
}

pub proof fn equation_unsaid<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, v: SignedVote<Ctx>, now: Round)
    ensures unsaid::<Ctx>(c, ms, h, v, now) == ({
        match signal::<Ctx>(c, ms, v, now) {
            Some(o) if !(h.announced)(v.message.round, o) => Some(o),
            _ => None,
        }
    }),
{
}

pub proof fn equation_select_action<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>)
    ensures select_action::<Ctx>(c, ms, h, m) == ({
        let b = tables::<Ctx>(c, ms);
        match m {
            Input::NewRound(_, r, _) => Some((r, RoundInput::NewRound(r))),
            Input::Proposal(p, ok) => match ref_mux_prop::<Ctx>(b, h.at, p.message, ok) {
                Some(x) => Some((p.message.round, x)), None => None,
            },
            Input::Vote(v) => match unsaid::<Ctx>(c, ms, h, v, h.at.round) {
                Some(o) => Some(ref_mux_threshold::<Ctx>(b, h.at, o, v.message.round)), None => None,
            },
            Input::CommitCertificate(x) => Some((x.round, ref_mux_commit::<Ctx>(b, h.at, x.round, x.value_id))),
            Input::PolkaCertificate(x) => ref_mux_polka::<Ctx>(b, h.at, x.round, x.value_id),
            _ => host_due::<Ctx>(m),
        }
    }),
{
}

pub proof fn equation_named<Ctx: Context>(h: History<Ctx>, m: Input<Ctx>)
    ensures named::<Ctx>(h, m) == ({
        match m { Input::NewRound(_, _, p) => Some(p), _ => h.proposer }
    }),
{
}

pub proof fn equation_where_told<Ctx: Context>(h: History<Ctx>, m: Input<Ctx>)
    ensures where_told::<Ctx>(h, m) == ({
        match m { Input::NewRound(_, r, _) => Position { round: r, ..h.at }, _ => h.at }
    }),
{
}

pub proof fn equation_available<Ctx: Context>(c: Me<Sh<Ctx>>, who: Option<Ctx::Address>)
    ensures available::<Ctx>(c, who) == ({
        who matches Some(p) && member(c.vals, p)
    }),
{
}

pub proof fn equation_predict_error<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>)
    ensures predict_error::<Ctx>(c, ms, h, m) == ({
        let who = named::<Ctx>(h, m);
        if reject::<Ctx>(c, ms, m) is Some { reject::<Ctx>(c, ms, m) }
        else if available::<Ctx>(c, who) || select_action::<Ctx>(c, ms, h, m) is None { None }
        else { Some(match who {
            None => Error::NoProposer(c.height, where_told::<Ctx>(h, m).round),
            Some(p) => Error::ProposerNotFound(p),
        }) }
    }),
{
}

pub proof fn equation_update_history<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>)
    ensures update_history::<Ctx>(c, ms, h, m) == ({
        if reject::<Ctx>(c, ms, m) is Some { h } else {
            let who = named::<Ctx>(h, m);
            let b = tables::<Ctx>(c, ms.push(m));
            let due = select_action::<Ctx>(c, ms, h, m);
            let w = starting::<Ctx>(b, where_told::<Ctx>(h, m), available::<Ctx>(c, who), due);
            History {
                at: finish::<Ctx>(b, w), proposer: who,
                announced: |q: Round, o: VKOutput<ValueId<Ctx>>| (h.announced)(q, o) || reports::<Ctx>(c, ms, m, h.at.round, q, o),
            }
        }
    }),
{
}

pub proof fn equation_history<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>)
    ensures history::<Ctx>(c, ms) == ({
        if ms.len() == 0 {
            History { at: Position { round: Round::Nil, step: Step::Unstarted, decided: false },
                proposer: None, announced: |q: Round, o: VKOutput<ValueId<Ctx>>| false }
        } else {
            update_history::<Ctx>(c, ms.drop_last(), history::<Ctx>(c, ms.drop_last()), ms.last())
        }
    }),
{
}

pub proof fn equation_matches_history<Ctx: Context>(a: Driver<Ctx>, h: History<Ctx>)
    ensures matches_history::<Ctx>(a, h) == ({
        &&& position::<Ctx>(a.round_state) == h.at && a.proposer == h.proposer
        &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] a.vote_keeper.said(q, o) == (h.announced)(q, o)
    }),
{
}

pub proof fn equation_counted<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, a: Driver<Ctx>, k: Call<Ctx>)
    ensures counted::<Ctx>(c, ms, a, k) == ({
        let h = history::<Ctx>(c, ms);
        &&& matches_history::<Ctx>(a, h)
        &&& match k {
            Call::Process(m, result) => {
                &&& refusal::<Ctx>(a, m) == reject::<Ctx>(c, ms, m)
                &&& (match result { Err(e) => Some(e), Ok(_) => None }) == predict_error::<Ctx>(c, ms, h, m)
                &&& reject::<Ctx>(c, ms, m) is None ==> amounts_to::<Ctx>(a, m) == select_action::<Ctx>(c, ms, h, m)
                &&& m matches Input::Vote(v) ==> {
                    &&& refusal::<Ctx>(a, m) is None == eligible::<Ctx>(c, m)
                    &&& eligible::<Ctx>(c, m) ==> forall|q: Round| #[trigger] answer::<Ctx>(a.vote_keeper, v, q, false) == unsaid::<Ctx>(c, ms, h, v, q)
                }
            },
            _ => true,
        }
    }),
{
}

// ---------------------------------------------------------------
// Evidence, certificate conversions and lookup on arbitrary inputs
// ---------------------------------------------------------------

// These equalities also cover inputs that could never appear in a keeper.
// In particular, neither comparison requires the round to be present.
pub proof fn equation_proposed_twice<Ctx: Context>(p: DoubleProposal<Ctx>, a: Ctx::Address)
    ensures proposed_twice::<Ctx>(p, a) == ({
        let (left, right) = (p.0.message, p.1.message);
        &&& left.validator_address == a && right.validator_address == a
        &&& left.height == right.height && left.round == right.round
        &&& left != right
    }),
{
}

pub proof fn equation_equivocates<Ctx: Context>(p: DoubleVote<Ctx>, a: Ctx::Address)
    ensures equivocates::<Ctx>(p, a) == ({
        let (left, right) = (p.0.message, p.1.message);
        &&& left.validator_address == a && right.validator_address == a
        &&& left.typ == right.typ && left.round == right.round
        &&& left.value != right.value
    }),
{
}

// Unlike the signature consequences in stamps_fixed, these also rule out
// rejecting a correctly lifted certificate.
pub proof fn equation_from_commit<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, x: ExtendedCommitCertificate<Ctx>, ty: RoundCertificateType, enter: Round)
    ensures from_commit::<Ctx>(e, x, ty, enter) == (e matches Some(y) && {
        &&& y.enter_round == enter && y.certificate.cert_type == ty
        &&& y.certificate.height == x.height && y.certificate.round == x.round
        &&& y.certificate.round_signatures@ == commit_sigs::<Ctx>(x)
    }),
{
}

pub proof fn equation_from_polka<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, x: PolkaCertificate<Ctx>)
    ensures from_polka::<Ctx>(e, x) == (e matches Some(y) && {
        &&& y.enter_round == x.round && y.certificate.cert_type == RoundCertificateType::Skip
        &&& y.certificate.height == x.height && y.certificate.round == x.round
        &&& y.certificate.round_signatures@ == polka_sigs::<Ctx>(x)
    }),
{
}

pub proof fn equation_trimmed<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>, y: CommitCertificate<Ctx>)
    ensures trimmed::<Ctx>(x, y) == ({
        &&& y.height == x.height && y.round == x.round && y.value_id == x.value_id
        &&& y.commit_signatures@ == x.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>|
            CommitSignature::<Ctx> { address: s.address, signature: s.signature })
    }),
{
}

pub proof fn equation_plays<Ctx: Context>(y: Sys<Sh<Ctx>>, i: int, m: Machine<Ctx>)
    ensures plays::<Ctx>(y, i, m) == (m.ok() && m.driver.me() == (Me::<Sh<Ctx>> {
        addr: y.procs[i], height: y.height, vals: y.vals, proposer: y.proposer })),
{
}

pub proof fn equation_weights<V: Leaf>(w: super::votekeeper::value_weights::ValuesWeights<V>, v: V)
    ensures
        w.wf() == w.value_weights.wf(),
        w.wt(v) == (match w.value_weights.spec_get(v) { Some(x) => x as nat, None => 0 }),
{
}

pub proof fn equation_spec_get<K: Leaf, V>(m: VecMap<K, V>, k: K)
    ensures m.spec_get(k) == at(m.entries@, k),
{
}

pub proof fn equation_idx<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType, a: Ctx::Address)
    ensures idx::<Ctx>(kv, k, a) == (
        if kv.len() == 0 { -1 }
        else if is_vote::<Ctx>(kv.last(), k, a) { kv.len() - 1 }
        else { idx::<Ctx>(kv.drop_last(), k, a) }),
{
}

pub proof fn equation_is_vote<Ctx: Context>(v: SignedVote<Ctx>, k: VoteType, a: Ctx::Address)
    ensures is_vote::<Ctx>(v, k, a) == (v.message.typ == k && v.message.validator_address == a),
{
}

pub proof fn equation_known<Ctx: Context>(ps: Props<Ctx>, m: Proposal<Ctx>, ok: Validity)
    ensures known::<Ctx>(ps, m, ok) == exists|i: int| 0 <= i < ps.len()
        && (#[trigger] ps[i]).0.message == m && ps[i].1 == ok,
{
}

pub proof fn equation_stored<Ctx: Context>(ps: Props<Ctx>, p: SignedProposal<Ctx>, ok: Validity)
    ensures stored::<Ctx>(ps, p, ok) == ({
        let i = place::<Ctx>(ps, p.message);
        if known::<Ctx>(ps, p.message, ok) { ps }
        else if i < 0 { ps.push((p, ok)) }
        else if ok == Validity::Valid { ps.update(i, (ps[i].0, ok)) }
        else { ps }
    }),
{
}

// Neither unique prior votes nor a keeper holding exactly these votes is required.
pub proof fn equation_pour<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>)
    ensures pour::<Ctx>(vals, kv, vs) == (if vs.len() == 0 { kv } else {
        let prior = pour::<Ctx>(vals, kv, vs.drop_last());
        if member(vals, vs.last().message.validator_address) { added::<Ctx>(prior, vs.last(), true) } else { prior }
    }),
{
}

pub proof fn equation_pour_said<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, now: Round, o: VKOutput<ValueId<Ctx>>)
    ensures pour_said::<Ctx>(vals, kv, vs, now, o) == (vs.len() > 0 && (
        pour_said::<Ctx>(vals, kv, vs.drop_last(), now, o)
        || (member(vals, vs.last().message.validator_address)
            && says_of::<Ctx>(vals, pour::<Ctx>(vals, kv, vs), vs.last(), now) == Some(o)))),
{
}

pub proof fn equation_poured_told<Ctx: Context>(a: VoteKeeper<Ctx>, b: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, now: Round)
    ensures poured_told::<Ctx>(a, b, r, vs, now) == forall|q: Round, o: VKOutput<ValueId<Ctx>>|
        #[trigger] b.said(q, o) == (a.said(q, o) || (q == r && pour_said::<Ctx>(a.vals(), a.kv(r), vs, now, o))),
{
}

// The vote case of stamped_fixed above gives the forward implication.
// This check uses arbitrary drivers and includes the converse.
pub proof fn equation_stamped_vote<Ctx: Context>(a: Driver<Ctx>, v: SignedVote<Ctx>, b: Driver<Ctx>)
    ensures stamped::<Ctx>(a, Input::Vote(v), b) == ({
        let (h, r, q) = (a.round_state.height, a.round_state.round, v.message.round);
        let e = b.round_certificate;
        exists|o: Option<VKOutput<ValueId<Ctx>>>|
            #[trigger] vote_applied::<Ctx>(a.vote_keeper, b.vote_keeper, v, r, false, o) && match o {
                Some(VKOutput::PrecommitAny) if q == r =>
                    of_votes::<Ctx>(e, h, after(r), r, RoundCertificateType::Precommit, b.vote_keeper.kv(r)),
                Some(VKOutput::SkipRound(_)) =>
                    of_votes::<Ctx>(e, h, q, q, RoundCertificateType::Skip, b.vote_keeper.kv(q)),
                Some(VKOutput::PrecommitValue(_)) if rv(q) > rv(r) =>
                    of_votes::<Ctx>(e, h, q, q, RoundCertificateType::Skip, b.vote_keeper.kv(q)),
                _ => e == a.round_certificate,
            }
    }),
{
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// The theorem's statement, with the premises it may have and the conclusions it must have.
pub proof fn theorem_stated<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (b: Seq<DState<Sh<Ctx>>>)
    requires
        3 * power(y.vals, |a: Ctx::Address| !y.procs.contains(a)) < total(y.vals),
        forall|i: int, j: int| 0 <= i < j < y.procs.len() ==> y.procs[i] != y.procs[j],
        ms.len() == y.procs.len(), forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]),
        one_at_a_time::<Ctx>(ms, ts, te), delivered::<Ctx>(y, ms, ts, te),
    ensures
        b.len() > 0, b[0] == dinit::<Sh<Ctx>>(y), forall|k: int| 0 <= k < b.len() - 1 ==> dnext::<Sh<Ctx>>(y, #[trigger] b[k], b[k + 1]),
        forall|k: int| 0 <= k < b.len() ==> agreement::<Sh<Ctx>>(#[trigger] b[k]) && inv::<Sh<Ctx>>(y, b[k]),
        b.last().nodes.len() == ms.len(),
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] b.last().nodes[i] == ms[i].driver.state() && ms[i].driver.wf(),
        b.last().net == network::<Ctx>(y, ms),
        agree::<Ctx>(ms),
        unique_ids::<Ctx>() ==> agree_values::<Ctx>(ms),
        forall|i: int| 0 <= i < ms.len() ==> {
            let m = #[trigger] ms[i];
            &&& votes_once::<Ctx>(m) && on_quorums::<Ctx>(y, network::<Ctx>(y, ms), m) && obeys_lock::<Ctx>(y, network::<Ctx>(y, ms), m)
            &&& never_loses::<Ctx>(m) && nothing_undone::<Ctx>(m.driver) && catches_up::<Ctx>(m)
            &&& shows_only_given::<Ctx>(m) && forgets_nothing::<Ctx>(m)
        },
{
    assert(sys_ok::<Sh<Ctx>>(y)) by {
        t::lemma_power_ext(y.vals, faulty::<Sh<Ctx>>(y), |a: Ctx::Address| !y.procs.contains(a));
    }
    theorem_exec_malachite::<Ctx>(y, ms, ts, te)
}

} // verus!
