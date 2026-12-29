//! How the driver's fields relate to the state its ghost log records, and why each input it feeds to the state machine
//! is a rule of the specification.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds, skips};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::{Output as RoundOutput, out_v};
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::proposal_keeper::*;
use super::model::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label};

verus! {

// ---------------------------------------------------------------
// The driver's fields and the log's state
// ---------------------------------------------------------------

/// Everything of the round state but its round.
pub open spec fn same<Ctx: Context>(rs: RoundState<Ctx>, s: Node<Sh<Ctx>>) -> bool {
    &&& s.step == stepv(rs.step)
    &&& s.locked == at_v::<Ctx>(rs.locked)
    &&& s.valid == at_v::<Ctx>(rs.valid)
    &&& s.decision == at_v::<Ctx>(rs.decision)
    &&& s.timers == timers_v(rs.scheduled_timeouts)
    &&& rs.decision is Some <==> rs.step == Step::Commit
}

/// The votes and certificates the keeper holds are of votes the log records as received.
pub open spec fn votes_in<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>) -> bool {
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
}

/// The proposal is of this height and from its round's proposer, and the log records it as received with this verdict.
pub open spec fn prop_in<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, p: Proposal<Ctx>, ok: bool) -> bool {
    n::has_prop::<Sh<Ctx>>(c, s, prop_v::<Ctx>(p), ok)
}

/// The proposals the keeper holds are proposals the log records as received, with their verdicts.
pub open spec fn props_in<Ctx: Context>(c: Me<Sh<Ctx>>, pk: ProposalKeeper<Ctx>, s: Node<Sh<Ctx>>) -> bool {
    &&& pk.wf()
    &&& pk.props(Round::Nil).len() == 0
    &&& forall|r: Round, i: int| 0 <= i < pk.props(r).len() ==> {
        let x = #[trigger] pk.props(r)[i];
        x.0.message.round == r && prop_in::<Ctx>(c, s, x.0.message, x.1 == Validity::Valid)
    }
}

/// `s` has whatever votes and proposals `s0` has.
pub open spec fn more<D: Dom>(s0: Node<D>, s: Node<D>) -> bool {
    &&& forall|v: t::Vote<D>| #[trigger] s0.votes.contains(v) ==> s.votes.contains(v)
    &&& forall|p: (t::Prop<D>, bool)| #[trigger] s0.props.contains(p) ==> s.props.contains(p)
}

// ---------------------------------------------------------------
// Tallies are quorums of received votes
// ---------------------------------------------------------------

pub proof fn lemma_reached<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>)
    requires votes_in::<Ctx>(c, vk, s), reached::<Ctx>(vk, r, k, id),
    ensures n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r), idv(id)), r != Round::Nil,
{
    let kv = vk.kv(r);
    let p = casts::<Ctx>(kv, k, id);
    let q = n::voters::<Sh<Ctx>>(s.votes, kindv(k), c.height, rv(r), idv(id));
    vk.lemma_kv(r);
    assert forall|i: int| 0 <= i < c.vals.len() && p((#[trigger] c.vals[i]).0) implies q(c.vals[i].0) by {
        let a = c.vals[i].0;
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, a) && kv[j].message.value == id;
        assert(vote_v::<Ctx>(vk.kv(r)[j].message) == n::mkvote::<Sh<Ctx>>(kindv(k), c.height, rv(r), idv(id), a));
    }
    lemma_power_mono(c.vals, p, q);
    if kv.len() == 0 { lemma_power_none(c.vals, p); }
}

pub proof fn lemma_reached_any<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round, k: VoteType)
    requires votes_in::<Ctx>(c, vk, s), reached_any::<Ctx>(vk, r, k),
    ensures n::has_any::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r)), r != Round::Nil,
{
    let kv = vk.kv(r);
    let p = voted::<Ctx>(kv, k);
    let q = n::any_voters::<Sh<Ctx>>(s.votes, kindv(k), c.height, rv(r));
    vk.lemma_kv(r);
    assert forall|i: int| 0 <= i < c.vals.len() && p((#[trigger] c.vals[i]).0) implies q(c.vals[i].0) by {
        let a = c.vals[i].0;
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, a);
        let id = idv(kv[j].message.value);
        assert(vote_v::<Ctx>(vk.kv(r)[j].message) == n::mkvote::<Sh<Ctx>>(kindv(k), c.height, rv(r), id, a));
    }
    lemma_power_mono(c.vals, p, q);
    if kv.len() == 0 { lemma_power_none(c.vals, p); }
}

pub proof fn lemma_skips<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round)
    requires votes_in::<Ctx>(c, vk, s), skips::<Ctx>(vk.vals(), vk.kv(r)),
    ensures n::has_skip::<Sh<Ctx>>(c.vals, s.votes, c.height, rv(r)),
{
    let kv = vk.kv(r);
    let p = seen::<Ctx>(kv);
    let q = n::round_voters::<Sh<Ctx>>(s.votes, c.height, rv(r));
    vk.lemma_kv(r);
    assert forall|i: int| 0 <= i < c.vals.len() && p((#[trigger] c.vals[i]).0) implies q(c.vals[i].0) by {
        let a = c.vals[i].0;
        let j = choose|j: int| 0 <= j < kv.len() && (#[trigger] kv[j]).message.validator_address == a;
        let v = vk.kv(r)[j].message;
        assert(vote_v::<Ctx>(v) == n::mkvote::<Sh<Ctx>>(kindv(v.typ), c.height, rv(r), idv(v.value), a));
    }
    lemma_power_mono(c.vals, p, q);
}

/// More than two thirds for one value is more than two thirds for anything, and more than one third at all.
pub proof fn lemma_reached_weaker<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>)
    ensures
        reached::<Ctx>(vk, r, k, id) ==> reached_any::<Ctx>(vk, r, k),
        reached_any::<Ctx>(vk, r, k) ==> skips::<Ctx>(vk.vals(), vk.kv(r)),
{
    let kv = vk.kv(r);
    let vals = vk.vals();
    assert forall|i: int| 0 <= i < vals.len() && casts::<Ctx>(kv, k, id)((#[trigger] vals[i]).0) implies voted::<Ctx>(kv, k)(vals[i].0) by {
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, vals[i].0) && kv[j].message.value == id;
        assert(is_vote::<Ctx>(kv[j], k, vals[i].0));
    }
    lemma_power_mono(vals, casts::<Ctx>(kv, k, id), voted::<Ctx>(kv, k));
    assert forall|i: int| 0 <= i < vals.len() && voted::<Ctx>(kv, k)((#[trigger] vals[i]).0) implies seen::<Ctx>(kv)(vals[i].0) by {
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, vals[i].0);
        assert(kv[j].message.validator_address == vals[i].0);
    }
    lemma_power_mono(vals, voted::<Ctx>(kv, k), seen::<Ctx>(kv));
}

pub proof fn lemma_more_quorum<D: Dom>(c: Me<D>, s0: Node<D>, s: Node<D>, k: t::Kind, r: int, id: Option<D::Id>)
    requires more::<D>(s0, s), n::has_quorum::<D>(c.vals, s0.votes, k, c.height, r, id),
    ensures n::has_quorum::<D>(c.vals, s.votes, k, c.height, r, id),
{
    lemma_power_mono(c.vals, n::voters::<D>(s0.votes, k, c.height, r, id), n::voters::<D>(s.votes, k, c.height, r, id));
}

pub proof fn lemma_more_any<D: Dom>(c: Me<D>, s0: Node<D>, s: Node<D>, k: t::Kind, r: int)
    requires more::<D>(s0, s), n::has_any::<D>(c.vals, s0.votes, k, c.height, r),
    ensures n::has_any::<D>(c.vals, s.votes, k, c.height, r),
{
    let p = n::any_voters::<D>(s0.votes, k, c.height, r);
    let q = n::any_voters::<D>(s.votes, k, c.height, r);
    assert forall|i: int| 0 <= i < c.vals.len() && p((#[trigger] c.vals[i]).0) implies q(c.vals[i].0) by {
        let id = choose|id: Option<D::Id>| s0.votes.contains(#[trigger] n::mkvote::<D>(k, c.height, r, id, c.vals[i].0));
        assert(s.votes.contains(n::mkvote::<D>(k, c.height, r, id, c.vals[i].0)));
    }
    lemma_power_mono(c.vals, p, q);
}

// ---------------------------------------------------------------
// Inputs that rest on what was received
// ---------------------------------------------------------------

/// The input rests on received votes and proposals. Such inputs wait in `pending_inputs`; none starts a round or leaves
/// one.
pub open spec fn grounded<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>) -> bool {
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
}

/// What the host may tell the driver at this point of its log, and what a commit or round of votes entitles it to.
pub open spec fn entitled<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>) -> bool {
    let r = rv(d.0);
    match d.1 {
        RoundInput::NewRound(q) => q == d.0 && s.step == n::Step::Unstarted,
        RoundInput::ProposeValue(v) => s.step == n::Step::Propose && r == s.round ==> s.asked,
        RoundInput::TimeoutPropose => true,
        RoundInput::TimeoutPrevote => true,
        RoundInput::TimeoutPrecommit => r == s.round ==> r < u32::MAX,
        RoundInput::SkipRound(q) => n::has_skip::<Sh<Ctx>>(c.vals, s.votes, c.height, rv(q)),
        // the value of a peer that decided
        RoundInput::ProposalAndPrecommitValue(p) => p.height == c.height
            && n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Precommit, c.height, rv(p.round), Some(pid::<Ctx>(p))),
        _ => grounded::<Ctx>(c, s, d),
    }
}

pub proof fn lemma_grounded_more<Ctx: Context>(c: Me<Sh<Ctx>>, s0: Node<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>)
    requires grounded::<Ctx>(c, s0, d), more::<Sh<Ctx>>(s0, s),
    ensures grounded::<Ctx>(c, s, d),
{
    match d.1 {
        RoundInput::InvalidProposal => {
            let p = choose|p: t::Prop<Sh<Ctx>>| #[trigger] n::has_prop::<Sh<Ctx>>(c, s0, p, false) && p.round == rv(d.0) && p.pol == -1;
            assert(n::has_prop::<Sh<Ctx>>(c, s, p, false));
        },
        RoundInput::ProposalAndPolkaPrevious(p) => { if rv(p.pol_round) >= 0 { lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Prevote, rv(p.pol_round), Some(pid::<Ctx>(p))); } },
        RoundInput::InvalidProposalAndPolkaPrevious(p) => { if rv(p.pol_round) >= 0 { lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Prevote, rv(p.pol_round), Some(pid::<Ctx>(p))); } },
        RoundInput::PolkaAny => { lemma_more_any::<Sh<Ctx>>(c, s0, s, t::Kind::Prevote, rv(d.0)); },
        RoundInput::PolkaNil => { lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Prevote, rv(d.0), None); },
        RoundInput::ProposalAndPolkaCurrent(p) => { lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Prevote, rv(d.0), Some(pid::<Ctx>(p))); },
        RoundInput::PrecommitAny => { lemma_more_any::<Sh<Ctx>>(c, s0, s, t::Kind::Precommit, rv(d.0)); },
        RoundInput::ProposalAndPrecommitValue(p) => { lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Precommit, rv(p.round), Some(pid::<Ctx>(p))); },
        _ => {},
    }
}

/// `mux_threshold` of a reached threshold rests on what was received.
pub proof fn lemma_threshold_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, th: VKOutput<ValueId<Ctx>>, r: Round)
    requires
        votes_in::<Ctx>(c, vk, s), props_in::<Ctx>(c, pk, s),
        match th {
            VKOutput::PolkaAny => reached_any::<Ctx>(vk, r, VoteType::Prevote),
            VKOutput::PolkaNil => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil),
            VKOutput::PolkaValue(v) => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(v)),
            VKOutput::PrecommitAny => reached_any::<Ctx>(vk, r, VoteType::Precommit),
            VKOutput::PrecommitValue(v) => reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(v)),
            VKOutput::SkipRound(q) => q == r && skips::<Ctx>(vk.vals(), vk.kv(r)),
        },
    ensures
        entitled::<Ctx>(c, s, mux_threshold::<Ctx>(pk, rs, th, r)),
        !(th is PrecommitValue || th is SkipRound) ==> grounded::<Ctx>(c, s, mux_threshold::<Ctx>(pk, rs, th, r)),
{
    match th {
        VKOutput::PolkaAny => { lemma_reached_any::<Ctx>(c, vk, s, r, VoteType::Prevote); },
        VKOutput::PolkaNil => { lemma_reached::<Ctx>(c, vk, s, r, VoteType::Prevote, NilOrVal::Nil); },
        VKOutput::PrecommitAny => { lemma_reached_any::<Ctx>(c, vk, s, r, VoteType::Precommit); },
        VKOutput::SkipRound(q) => { lemma_skips::<Ctx>(c, vk, s, r); },
        VKOutput::PrecommitValue(v) => {
            lemma_reached::<Ctx>(c, vk, s, r, VoteType::Precommit, NilOrVal::Val(v));
            lemma_reached_weaker::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(v));
            lemma_reached_any::<Ctx>(c, vk, s, r, VoteType::Precommit);
            lemma_skips::<Ctx>(c, vk, s, r);
            lemma_place_id::<Ctx>(pk.props(r), v);
        },
        VKOutput::PolkaValue(v) => {
            lemma_reached::<Ctx>(c, vk, s, r, VoteType::Prevote, NilOrVal::Val(v));
            lemma_reached_weaker::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(v));
            lemma_reached_any::<Ctx>(c, vk, s, r, VoteType::Prevote);
            lemma_place_id::<Ctx>(pk.props(rs.round), v);
        },
    }
}

/// `mux_prop` of a stored proposal rests on what was received.
pub proof fn lemma_prop_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, p: Proposal<Ctx>, ok: Validity)
    requires votes_in::<Ctx>(c, vk, s), p.round != Round::Nil, prop_in::<Ctx>(c, s, p, ok == Validity::Valid),
    ensures mux_prop::<Ctx>(vk, rs, p, ok) matches Some(x) ==> grounded::<Ctx>(c, s, (p.round, x)),
{
    let id = pid::<Ctx>(p);
    if has_previous::<Ctx>(vk, rs, p) { lemma_reached::<Ctx>(c, vk, s, p.pol_round, VoteType::Prevote, NilOrVal::Val(id)); }
    if reached::<Ctx>(vk, p.round, VoteType::Precommit, NilOrVal::Val(id)) { lemma_reached::<Ctx>(c, vk, s, p.round, VoteType::Precommit, NilOrVal::Val(id)); }
    if reached::<Ctx>(vk, p.round, VoteType::Prevote, NilOrVal::Val(id)) { lemma_reached::<Ctx>(c, vk, s, p.round, VoteType::Prevote, NilOrVal::Val(id)); }
    if ok != Validity::Valid { assert(n::has_prop::<Sh<Ctx>>(c, s, prop_v::<Ctx>(p), false)); }
}

/// All inputs found after a step change rest on what was received.
pub proof fn lemma_step_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, r: Round)
    requires votes_in::<Ctx>(c, vk, s), props_in::<Ctx>(c, pk, s), rs.step == Step::Propose ==> rs.round == r,
    ensures forall|j: int| 0 <= j < mux_step::<Ctx>(vk, pk, rs, r).len() ==> grounded::<Ctx>(c, s, #[trigger] mux_step::<Ctx>(vk, pk, rs, r)[j]),
{
    let ps = pk.props(r);
    let a = mux_all::<Ctx>(vk, pk, rs, r, ps);
    let b = non_value::<Ctx>(vk, r);
    lemma_mux_all::<Ctx>(vk, pk, rs, r, ps);
    assert forall|j: int| 0 <= j < mux_step::<Ctx>(vk, pk, rs, r).len() implies grounded::<Ctx>(c, s, #[trigger] mux_step::<Ctx>(vk, pk, rs, r)[j]) by {
        let x = mux_step::<Ctx>(vk, pk, rs, r)[j];
        if j < a.len() {
            assert(x == a[j]);
            let i = choose|i: int| 0 <= i < ps.len() && #[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) == Some(a[j]);
            let p = pk.props(r)[i].0.message;
            assert(p.round == r);
            if rs.step == Step::Propose {
                lemma_prop_grounded::<Ctx>(c, vk, rs, s, p, ps[i].1);
            } else {
                lemma_threshold_grounded::<Ctx>(c, vk, pk, rs, s, VKOutput::PolkaValue(pid::<Ctx>(p)), r);
            }
        } else {
            let th = b[j - a.len()];
            assert(x == mux_threshold::<Ctx>(pk, rs, th, r));
            lemma_threshold_grounded::<Ctx>(c, vk, pk, rs, s, th, r);
        }
    }
}

// ---------------------------------------------------------------
// An input is a rule
// ---------------------------------------------------------------

/// The rule an input stands for.
pub open spec fn rule_of<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, d: Due<Ctx>, peer: bool) -> Label<Sh<Ctx>> {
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
}

/// The input changed something or handed something out.
pub open spec fn acts<Ctx: Context>(rs: RoundState<Ctx>, nx: Next<Ctx>) -> bool {
    nx.out is Some || nx.s != rs || nx.timers != timers_v(rs.scheduled_timeouts)
}

/// The log's state after the input.
pub open spec fn post_of<Ctx: Context>(s: Node<Sh<Ctx>>, d: Due<Ctx>, nx: Next<Ctx>) -> Node<Sh<Ctx>> {
    Node {
        round: rv(nx.s.round), step: stepv(nx.s.step), locked: at_v::<Ctx>(nx.s.locked), valid: at_v::<Ctx>(nx.s.valid), decision: at_v::<Ctx>(nx.s.decision),
        asked: match d.1 {
            RoundInput::NewRound(_) => nx.out matches Some(RoundOutput::GetValueAndScheduleTimeout(_, _, _)),
            RoundInput::ProposeValue(_) => false,
            RoundInput::SkipRound(_) => false,
            RoundInput::TimeoutPrecommit => false,
            _ => s.asked,
        },
        timers: nx.timers, votes: s.votes, props: s.props,
    }
}

pub open spec fn flat<Ctx: Context>(o: Option<RoundOutput<Ctx>>) -> Seq<t::Out<Sh<Ctx>>> {
    match o { Some(x) => out_v::<Ctx>(x), None => Seq::empty() }
}

/// An input the driver is entitled to either does nothing, or does exactly what its rule says.
pub proof fn lemma_input_is_rule<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, rs: RoundState<Ctx>, proposer: Ctx::Address, d: Due<Ctx>, peer: bool)
    requires
        same::<Ctx>(rs, s), rs.height == c.height, rs.round != Round::Nil, rv(rs.round) == s.round,
        entitled::<Ctx>(c, s, d), !peer && d.1 is ProposalAndPrecommitValue ==> grounded::<Ctx>(c, s, d),
        d.1 is NewRound ==> d.0 == rs.round && proposer == (c.proposer)(s.round),
    ensures ({
        let nx = next_of::<Ctx>(rs, c.addr, proposer, d.0, d.1);
        &&& !acts::<Ctx>(rs, nx) ==> nx.out is None && nx.s == rs && nx.timers == s.timers
        &&& acts::<Ctx>(rs, nx) ==> n::rule::<Sh<Ctx>>(c, s, rule_of::<Ctx>(c, s, d, peer), post_of::<Ctx>(s, d, nx), flat::<Ctx>(nx.out))
        &&& nx.s.round != Round::Nil && nx.s.height == rs.height
        &&& nx.s.decision is Some <==> nx.s.step == Step::Commit
    }),
{
    let nx = next_of::<Ctx>(rs, c.addr, proposer, d.0, d.1);
    let l = rule_of::<Ctx>(c, s, d, peer);
    let post = post_of::<Ctx>(s, d, nx);
    let out = flat::<Ctx>(nx.out);
    assert(rs.round == d.0 ==> rv(d.0) == s.round);
    if acts::<Ctx>(rs, nx) {
        assert(s.timers.insert(t::Clock::Prevote) == s.timers || !s.timers.contains(t::Clock::Prevote)) by {
            if s.timers.contains(t::Clock::Prevote) { assert(s.timers.insert(t::Clock::Prevote) =~= s.timers); }
        }
        assert(s.timers.insert(t::Clock::Precommit) == s.timers || !s.timers.contains(t::Clock::Precommit)) by {
            if s.timers.contains(t::Clock::Precommit) { assert(s.timers.insert(t::Clock::Precommit) =~= s.timers); }
        }
        match d.1 {
            RoundInput::NewRound(q) => {
                if c.addr == proposer {
                    if rs.valid is None {
                        assert(out =~= seq![t::Out::<Sh<Ctx>>::Schedule(t::Clock::Propose, s.round), t::Out::<Sh<Ctx>>::GetValue(s.round)]);
                    }
                }
                assert(n::rule::<Sh<Ctx>>(c, s, l, post, out));
            },
            RoundInput::InvalidProposal => {
                let p = choose|p: t::Prop<Sh<Ctx>>| #[trigger] n::has_prop::<Sh<Ctx>>(c, s, p, false) && p.round == rv(d.0) && p.pol == -1;
                assert(n::has_prop::<Sh<Ctx>>(c, s, p, false) && p.round == rv(d.0) && p.pol == -1);
                assert(n::rule::<Sh<Ctx>>(c, s, l, post, out));
            },
            _ => { assert(n::rule::<Sh<Ctx>>(c, s, l, post, out)); },
        }
    }
}

} // verus!
