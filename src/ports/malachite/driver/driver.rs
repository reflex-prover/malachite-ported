//! Driver for the state machine of the Malachite consensus engine at a given height.
use vstd::prelude::*;
use super::super::reference::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::evidence::{EvidenceMap as VoteEvidenceMap, MAX_EVIDENCE_PER_VALIDATOR};
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied, votes_for, in_pairs, skips, two_thirds, says_of};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::{Output as RoundOutput, out_v};
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::output::*;
use super::error::Error;
use super::proposal_keeper::{self, *};
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::feed::*;
use super::prompt::*;
use super::glue::*;
use super::takes::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, one_correct, total, lemma_power_mono, lemma_power_ext};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label, init_node};
use crate::protocol::Tendermint::ghost_log::{Tm, state_of, outs, ins, rules, log_ok, new_log, record};
use crate::protocol::ghost_log_handle::GLog;

verus! {

/// Driver for the state machine of the Malachite consensus engine at a given height.
#[verifier::reject_recursive_types(Ctx)]
pub struct Driver<Ctx: Context> {
    /// The context of the consensus engine,
    /// for defining the concrete data types and signature scheme.
    pub ctx: Ctx,

    /// The address of the node.
    pub address: Ctx::Address,

    /// Quorum thresholds
    pub threshold_params: ThresholdParams,

    /// The validator set at the current height
    pub validator_set: Ctx::ValidatorSet,

    /// The proposer for the current round, None for round nil.
    pub proposer: Option<Ctx::Address>,

    /// The proposals to decide on.
    pub proposal_keeper: ProposalKeeper<Ctx>,

    /// The vote keeper.
    pub vote_keeper: VoteKeeper<Ctx>,

    /// The state of the round state machine.
    pub round_state: RoundState<Ctx>,

    /// The pending inputs to be processed next, if any.
    /// The first element of the tuple is the round at which that input has been emitted.
    pub pending_inputs: Vec<(Round, RoundInput<Ctx>)>,

    pub last_prevote: Option<Vote<Ctx>>,
    pub last_precommit: Option<Vote<Ctx>>,

    /// The certificate that justifies moving to the `enter_round` specified in the `EnterRoundCertificate.
    pub round_certificate: Option<EnterRoundCertificate<Ctx>>,

    /// Ghost: the log of the process this driver is, at its height.
    pub log: Tracked<GLog<Tm<Sh<Ctx>>>>,

    /// Ghost: the host has kept to the order in which nothing is dropped (`in_order`).
    pub orderly: Ghost<bool>,
}

/// A driver that has not begun its height.
pub open spec fn begun<Ctx: Context>(d: Driver<Ctx>, height: Ctx::Height, validator_set: Ctx::ValidatorSet, address: Ctx::Address, proposer: spec_fn(int) -> Ctx::Address) -> bool {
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
}

/// `sub` of `process`: the input is taken, up to the state machine's first output.
pub open spec fn applied_ok<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>) -> bool {
    match refusal::<Ctx>(d0, msg) {
        Some(e) => r == Err::<Option<RoundOutput<Ctx>>, Error<Ctx>>(e) && d1 == d0,
        None => {
            &&& work::<Ctx>(d1) == initial_work::<Ctx>(d0, msg, d1)
            &&& d1.held() && stays::<Ctx>(d0, d1) && kept::<Ctx>(d0, msg, d1)
            &&& d1.proposer == proposer_after::<Ctx>(d0, msg) && d1.orderly == d0.orderly
            &&& d1.last_prevote == d0.last_prevote && d1.last_precommit == d0.last_precommit
            &&& exists|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, msg, d1, more)
            &&& stamped::<Ctx>(d0, msg, d1) && prompt_but::<Ctx>(d0, msg, d1, todo_of::<Ctx>(d1.pending_inputs@))
            &&& d1.owes(todo_of::<Ctx>(d1.pending_inputs@), d0.past())
            &&& match r {
                Ok(o) => d1.handed() == d0.handed() + flat::<Ctx>(o),
                Err(e) => d1.handed() == d0.handed() && !d1.live() && e == no_proposer::<Ctx>(d1) && d1.round_state == told::<Ctx>(d0, msg),
            }
            &&& r is Err == (!d1.live() && amounts_to::<Ctx>(d0, msg) is Some) && (!d1.live() ==> idle::<Ctx>(d0, msg, d1))
            &&& if let Ok(Some(o)) = r { d1.live() && liftable::<Ctx>(d1, o) } else { d1.pending_inputs@.len() == 0 }
        },
    }
}

/// The driver before an input it is given in accordance with its contract.
pub open spec fn ready<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> bool {
    &&& d.wf() && host_ok::<Ctx>(d, msg)
    &&& d.orderly@ && refusal::<Ctx>(d, msg) is None ==> in_order::<Ctx>(d, msg)
}

/// The driver after the input's messages are stored and recorded, before the state machine is fed.
pub open spec fn taken<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>) -> bool {
    &&& dm.held() && stays::<Ctx>(d0, dm) && kept::<Ctx>(d0, msg, dm)
    &&& dm.proposer == proposer_after::<Ctx>(d0, msg) && dm.orderly == d0.orderly
    &&& dm.pending_inputs@.len() == 0 && dm.round_state == told::<Ctx>(d0, msg)
    &&& dm.last_prevote == d0.last_prevote && dm.last_precommit == d0.last_precommit && restamped::<Ctx>(d0, dm)
    &&& dm.followed() == d0.followed() + received::<Ctx>(msg)
    &&& dm.heard() == d0.heard() + messages::<Ctx>(msg)
    &&& dm.handed() == d0.handed()
}

proof fn lemma_vote_refused<Ctx: Context>(d: Driver<Ctx>, v: SignedVote<Ctx>)
    requires v.message.height != d.round_state.height,
    ensures applied_ok::<Ctx>(d, Input::Vote(v), d, Err(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: d.round_state.height })),
{
}

/// A threshold is always something for the state machine.
proof fn lemma_threshold_input<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, o: VKOutput<ValueId<Ctx>>, r: Round)
    ensures !(mux_threshold::<Ctx>(pk, rs, o, r).1 is NoInput),
{
}

/// A vote of the driver's height, before its sender is looked up.
proof fn lemma_vote_ready<Ctx: Context>(d: Driver<Ctx>, v: SignedVote<Ctx>)
    requires ready::<Ctx>(d, Input::Vote(v)), v.message.height == d.round_state.height,
    ensures d.held(), d.vote_keeper.wf(), rv(d.round_state.round) < u32::MAX, v.message.round != Round::Nil,
{
}

pub open spec fn listed<Ctx: Context>(d: Driver<Ctx>, a: Ctx::Address) -> bool {
    exists|i: int| 0 <= i < d.validator_set.vals().len() && (#[trigger] d.validator_set.vals()[i]).address == a
}

/// The vote of a stranger is refused, and a validator's is not.
proof fn lemma_vote_sender<Ctx: Context>(d: Driver<Ctx>, v: SignedVote<Ctx>)
    requires ready::<Ctx>(d, Input::Vote(v)), v.message.height == d.round_state.height,
    ensures
        listed::<Ctx>(d, v.message.validator_address) ==> refusal::<Ctx>(d, Input::Vote(v)) is None,
        !listed::<Ctx>(d, v.message.validator_address) ==> applied_ok::<Ctx>(d, Input::Vote(v), d, Err(Error::ValidatorNotFound(v.message.validator_address))),
{
    let vs = d.validator_set.vals();
    assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] vs[i]).address == d.me().vals[i].0 by {}
    if member(d.me().vals, v.message.validator_address) {
        let i = choose|i: int| 0 <= i < d.me().vals.len() && (#[trigger] d.me().vals[i]).0 == v.message.validator_address;
        assert(vs[i].address == v.message.validator_address);
    }
}

/// What a fit input gives `apply_input`.
proof fn lemma_fits<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>)
    requires fit::<Ctx>(d0, msg, dm, d),
    ensures dm.held(), dm.keepers_ok(), no_panic::<Ctx>(dm, d), may::<Ctx>(dm, d, false),
{
}

/// What came from the network, or as a certificate, is not a word of the host's.
proof fn lemma_unasked<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>)
    requires ready::<Ctx>(d0, msg), refusal::<Ctx>(d0, msg) is None, msg is Vote || msg is Proposal || msg is CommitCertificate || msg is PolkaCertificate, taken::<Ctx>(d0, msg, dm),
    ensures asked_for::<Ctx>(d0, msg).len() == 0, dm.proposer is Some || !dm.orderly@,
{
}

/// A fit input is fed.
proof fn lemma_fit_applied<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>, d1: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
    requires
        ready::<Ctx>(d0, msg), refusal::<Ctx>(d0, msg) is None, msg is Vote || msg is Proposal || msg is CommitCertificate || msg is PolkaCertificate,
        fit::<Ctx>(d0, msg, dm, d), fed::<Ctx>(dm, d1, d, r), noted::<Ctx>(dm, d1, d, false, r), stamped::<Ctx>(d0, msg, dm),
    ensures applied_ok::<Ctx>(d0, msg, d1, r),
{
    lemma_unasked::<Ctx>(d0, msg, dm);
    lemma_applied::<Ctx>(d0, msg, dm, d, false, d1, d1, r);
}

pub proof fn lemma_no_todo<Ctx: Context>(q: Seq<Due<Ctx>>)
    requires q.len() == 0,
    ensures todo_of::<Ctx>(q) == ISet::<Due<Ctx>>::empty(),
{
    assert(todo_of::<Ctx>(q) =~= ISet::<Due<Ctx>>::empty());
}

/// Feeding what an input amounts to, and what `apply` claims.
proof fn lemma_applied<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>, peer: bool, d1: Driver<Ctx>, d2: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
    requires
        refusal::<Ctx>(d0, msg) is None, taken::<Ctx>(d0, msg, dm), dm.proposer is Some || !dm.orderly@,
        may::<Ctx>(dm, d, peer), dm.owes(one::<Ctx>(d), d0.past()), amounts_to::<Ctx>(d0, msg) == Some(d), fed::<Ctx>(dm, d1, d, r), noted::<Ctx>(dm, d1, d, peer, r),
        // the host's rule, or one that rests on evidence
        step_rules::<Ctx>(dm, d, peer) == asked_for::<Ctx>(d0, msg)
            || (asked_for::<Ctx>(d0, msg).len() == 0 && by_evidence::<Sh<Ctx>>(rule_of::<Ctx>(dm.me(), dm.st(), d, peer))),
        d2 == (Driver::<Ctx> { round_certificate: d2.round_certificate, ..d1 }),
        d2.round_certificate matches Some(e) ==> justifies::<Ctx>(d1.me(), d1.st(), e),
        passport::<Ctx>(d0, step_rules::<Ctx>(dm, d, peer), d2), stamped::<Ctx>(d0, msg, d2), called_for::<Ctx>(d0, msg, dm, one::<Ctx>(d)),
        msg matches Input::NewRound(_, q, _) ==> d == (q, RoundInput::<Ctx>::NewRound(q)) && (dm.live() ==> dm.round_state.step == Step::Unstarted),
        peer == (msg is SyncDecision),
    ensures applied_ok::<Ctx>(d0, msg, d2, r),
{
    lemma_start::<Ctx>(d0, msg, dm, d, d1, r);
    let a = asked_for::<Ctx>(d0, msg);
    let sr = step_rules::<Ctx>(dm, d, peer);
    let more = if sr == a { Seq::<Label<Sh<Ctx>>>::empty() } else { sr };
    assert(a + more =~= sr);
    assert(d2.me() == d1.me() && d2.st() == d1.st());
    assert(d2.held());
    assert(d2.followed() =~= d0.followed() + received::<Ctx>(msg) + a + more);
    assert(led::<Ctx>(d0, msg, d2.live(), d2.proposer, a + more)) by { reveal(led); }
    assert(new_rules::<Ctx>(d0, msg, d2, more));
    lemma_no_todo::<Ctx>(dm.pending_inputs@);
    lemma_prompt_first::<Ctx>(d0, msg, dm, d, peer, d1, r);
    let rest = ISet::<Due<Ctx>>::empty();
    lemma_feed_owes::<Ctx>(dm, d1, d, peer, r, one::<Ctx>(d), rest, d0.past());
    assert(with_pending::<Ctx>(rest, d1) =~= todo_of::<Ctx>(d1.pending_inputs@));
    assert(d1.owes(todo_of::<Ctx>(d1.pending_inputs@), d0.past()));
    assert(d2.owes(todo_of::<Ctx>(d2.pending_inputs@), d0.past()));
    assert(kept::<Ctx>(d0, msg, d2))
}

/// When the messages stored call for nothing.
pub proof fn lemma_applied_none<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>)
    requires refusal::<Ctx>(d0, msg) is None, taken::<Ctx>(d0, msg, dm), dm.owes(ISet::empty(), d0.past()), amounts_to::<Ctx>(d0, msg) is None, asked_for::<Ctx>(d0, msg).len() == 0, stamped::<Ctx>(d0, msg, dm),
        called_for::<Ctx>(d0, msg, dm, ISet::empty()), !(msg is NewRound),
    ensures applied_ok::<Ctx>(d0, msg, dm, Ok(None)),
{
    assert(dm.pending_inputs@ =~= Seq::empty());
    let more = Seq::<Label<Sh<Ctx>>>::empty();
    assert(dm.followed() =~= d0.followed() + received::<Ctx>(msg) + asked_for::<Ctx>(d0, msg) + more);
    assert(led::<Ctx>(d0, msg, dm.live(), dm.proposer, asked_for::<Ctx>(d0, msg) + more)) by { reveal(led); }
    assert(new_rules::<Ctx>(d0, msg, dm, more));
    lemma_no_todo::<Ctx>(dm.pending_inputs@);
    lemma_prompt_none::<Ctx>(d0, msg, dm, todo_of::<Ctx>(dm.pending_inputs@));
    assert(dm.handed() =~= d0.handed() + flat::<Ctx>(None));
}

/// The first vote of each validator.
pub open spec fn first_each<Ctx: Context>(kv: Seq<SignedVote<Ctx>>) -> Seq<SignedVote<Ctx>>
    decreases kv.len(),
{
    if kv.len() == 0 { Seq::empty() } else {
        let d = first_each::<Ctx>(kv.drop_last());
        if seen::<Ctx>(kv.drop_last())(kv.last().message.validator_address) { d } else { d.push(kv.last()) }
    }
}

proof fn lemma_first_each<Ctx: Context>(kv: Seq<SignedVote<Ctx>>)
    ensures
        forall|i: int| 0 <= i < first_each::<Ctx>(kv).len() ==> kv.contains(#[trigger] first_each::<Ctx>(kv)[i]),
        forall|a: Ctx::Address| #[trigger] seen::<Ctx>(kv)(a) ==> seen::<Ctx>(first_each::<Ctx>(kv))(a),
        forall|i: int, j: int| 0 <= i < j < first_each::<Ctx>(kv).len() ==> (#[trigger] first_each::<Ctx>(kv)[i]).message.validator_address != (#[trigger] first_each::<Ctx>(kv)[j]).message.validator_address,
    decreases kv.len(),
{
    if kv.len() > 0 {
        let k = kv.drop_last();
        let d = first_each::<Ctx>(k);
        let e = first_each::<Ctx>(kv);
        lemma_first_each::<Ctx>(k);
        assert forall|i: int| 0 <= i < e.len() implies kv.contains(#[trigger] e[i]) by {
            if i < d.len() {
                assert(k.contains(d[i]));
                let j = choose|j: int| 0 <= j < k.len() && k[j] == d[i];
                assert(kv[j] == e[i]);
            } else {
                assert(kv[kv.len() - 1] == e[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < e.len() implies (#[trigger] e[i]).message.validator_address != (#[trigger] e[j]).message.validator_address by {
            assert(e[i] == d[i]);
            if j < d.len() { assert(e[j] == d[j]); } else {
                assert(k.contains(d[i]));
                let m = choose|m: int| 0 <= m < k.len() && k[m] == d[i];
                assert(k[m].message.validator_address == e[i].message.validator_address);
                assert(!seen::<Ctx>(k)(kv.last().message.validator_address));
            }
        }
        assert forall|a: Ctx::Address| #[trigger] seen::<Ctx>(kv)(a) implies seen::<Ctx>(e)(a) by {
            let i = choose|i: int| 0 <= i < kv.len() && (#[trigger] kv[i]).message.validator_address == a;
            if i < k.len() || seen::<Ctx>(k)(a) {
                if i < k.len() { assert(k[i].message.validator_address == a); }
                assert(seen::<Ctx>(k)(a));
                assert(seen::<Ctx>(d)(a));
                let j = choose|j: int| 0 <= j < d.len() && (#[trigger] d[j]).message.validator_address == a;
                assert(e[j].message.validator_address == a);
            } else {
                assert(e[d.len() as int].message.validator_address == a);
            }
        }
    }
}

/// The precommits among the votes.
pub open spec fn is_precommit<Ctx: Context>() -> spec_fn(SignedVote<Ctx>) -> bool { |v: SignedVote<Ctx>| v.message.typ == VoteType::Precommit }

/// A round certificate made of these votes.
pub open spec fn made_of<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, votes: Seq<SignedVote<Ctx>>) -> bool {
    &&& e matches Some(x)
    &&& x.enter_round == enter && x.certificate.height == h && x.certificate.round == r && x.certificate.cert_type == ty
    &&& x.certificate.round_signatures@ == votes.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v))
}

/// Each validator still has one vote of a kind among those a filter keeps.
pub proof fn lemma_filter_one_each<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, p: spec_fn(SignedVote<Ctx>) -> bool)
    requires one_each::<Ctx>(kv),
    ensures one_each::<Ctx>(kv.filter(p)),
    decreases kv.len(),
{
    reveal(Seq::filter);
    if kv.len() > 0 {
        let k = kv.drop_last();
        let (f, g) = (k.filter(p), kv.filter(p));
        assert(one_each::<Ctx>(k)) by {
            assert forall|i: int, j: int| 0 <= i < k.len() && 0 <= j < k.len() && i != j implies
                !((#[trigger] k[i]).message.typ == (#[trigger] k[j]).message.typ && k[i].message.validator_address == k[j].message.validator_address) by { assert(k[i] == kv[i] && k[j] == kv[j]); }
        }
        lemma_filter_one_each::<Ctx>(k, p);
        lemma_filtered::<Ctx>(k, p);
        if p(kv.last()) {
            assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]).message.typ == kv.last().message.typ && f[i].message.validator_address == kv.last().message.validator_address) by {
                assert(k.contains(f[i]));
                let m = choose|m: int| 0 <= m < k.len() && k[m] == f[i];
                assert(kv[m] == f[i] && kv[kv.len() - 1] == kv.last());
            }
            assert forall|i: int, j: int| 0 <= i < g.len() && 0 <= j < g.len() && i != j implies
                !((#[trigger] g[i]).message.typ == (#[trigger] g[j]).message.typ && g[i].message.validator_address == g[j].message.validator_address) by {
                if i < f.len() { assert(g[i] == f[i]); }
                if j < f.len() { assert(g[j] == f[j]); }
            }
        }
    }
}

/// What the two makers of a round certificate choose among the stored votes.
proof fn lemma_of_votes<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, kv: Seq<SignedVote<Ctx>>, votes: Seq<SignedVote<Ctx>>)
    requires
        made_of::<Ctx>(e, h, enter, r, ty, votes), one_each::<Ctx>(kv),
        votes == (match ty { RoundCertificateType::Skip => first_each::<Ctx>(kv), RoundCertificateType::Precommit => kv.filter(is_precommit::<Ctx>()) }),
    ensures of_votes::<Ctx>(e, h, enter, r, ty, kv),
{
    let y = e->Some_0;
    let gs = y.certificate.round_signatures@;
    lemma_first_each::<Ctx>(kv);
    lemma_filtered::<Ctx>(kv, is_precommit::<Ctx>());
    lemma_filter_one_each::<Ctx>(kv, is_precommit::<Ctx>());
    assert forall|i: int| 0 <= i < gs.len() implies exists|j: int| 0 <= j < kv.len() && #[trigger] gs[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j]) by {
        assert(gs[i] == round_sig::<Ctx>(votes[i]));
        assert(kv.contains(votes[i]));
        let j = choose|j: int| 0 <= j < kv.len() && kv[j] == votes[i];
        assert(gs[i] == round_sig::<Ctx>(kv[j]) && belongs::<Ctx>(ty, kv[j]));
    }
    assert forall|i: int, j: int| 0 <= i < j < gs.len() implies (#[trigger] gs[i]).address != (#[trigger] gs[j]).address by {
        assert(gs[i] == round_sig::<Ctx>(votes[i]) && gs[j] == round_sig::<Ctx>(votes[j]));
        if ty == RoundCertificateType::Precommit { assert(votes[i].message.typ == VoteType::Precommit && votes[j].message.typ == VoteType::Precommit); }
    }
    assert forall|j: int| 0 <= j < kv.len() && belongs::<Ctx>(ty, #[trigger] kv[j]) implies round_signers::<Ctx>(y.certificate)(kv[j].message.validator_address) by {
        let a = kv[j].message.validator_address;
        let m = if ty == RoundCertificateType::Skip {
            assert(seen::<Ctx>(kv)(a));
            assert(seen::<Ctx>(votes)(a));
            choose|m: int| 0 <= m < votes.len() && (#[trigger] votes[m]).message.validator_address == a
        } else {
            assert(kv.contains(kv[j]));
            assert(votes.contains(kv[j]));
            choose|m: int| 0 <= m < votes.len() && votes[m] == kv[j]
        };
        assert(gs[m] == round_sig::<Ctx>(votes[m]));
        assert(gs[m].address == a);
    }
}

/// A certificate made of received votes of enough validators justifies its round.
proof fn lemma_made_justifies<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, e: EnterRoundCertificate<Ctx>, enter: Round, r: Round, ty: RoundCertificateType, votes: Seq<SignedVote<Ctx>>, p: spec_fn(Ctx::Address) -> bool)
    requires
        votes_in::<Ctx>(c, vk, s), made_of::<Ctx>(Some(e), c.height, enter, r, ty, votes),
        forall|i: int| 0 <= i < votes.len() ==> vk.kv(r).contains(#[trigger] votes[i]) && (ty == RoundCertificateType::Precommit ==> votes[i].message.typ == VoteType::Precommit),
        forall|a: Ctx::Address| #[trigger] p(a) ==> exists|i: int| 0 <= i < votes.len() && (#[trigger] votes[i]).message.validator_address == a,
        match ty { RoundCertificateType::Skip => enter == r && one_correct(c.vals, p), RoundCertificateType::Precommit => rv(enter) == rv(r) + 1 && quorum(c.vals, p) },
    ensures justifies::<Ctx>(c, s, e),
{
    let x = e.certificate;
    vk.lemma_kv(r);
    assert forall|i: int| 0 <= i < x.round_signatures@.len() implies {
        let g = #[trigger] x.round_signatures@[i];
        &&& s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(g.vote_type), c.height, rv(x.round), idv(g.value_id), g.address))
        &&& x.cert_type == RoundCertificateType::Precommit ==> g.vote_type == VoteType::Precommit
    } by {
        let v = votes[i];
        assert(x.round_signatures@[i] == round_sig::<Ctx>(v));
        assert(vk.kv(r).contains(votes[i]));
        let j = choose|j: int| 0 <= j < vk.kv(r).len() && vk.kv(r)[j] == v;
        assert(s.votes.contains(vote_v::<Ctx>(vk.kv(r)[j].message)));
    }
    assert forall|i: int| 0 <= i < c.vals.len() && p((#[trigger] c.vals[i]).0) implies round_signers::<Ctx>(x)(c.vals[i].0) by {
        let a = c.vals[i].0;
        let j = choose|j: int| 0 <= j < votes.len() && (#[trigger] votes[j]).message.validator_address == a;
        assert(x.round_signatures@[j].address == a);
    }
    lemma_power_mono(c.vals, p, round_signers::<Ctx>(x));
}

/// A round certificate made of a checked certificate's received votes justifies its round.
pub proof fn lemma_signed_justifies<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, e: EnterRoundCertificate<Ctx>, k: VoteType, r: Round, id: ValueId<Ctx>, p: spec_fn(Ctx::Address) -> bool)
    requires
        e.certificate.height == c.height, e.certificate.round == r, quorum(c.vals, p),
        match e.certificate.cert_type { RoundCertificateType::Skip => e.enter_round == r, RoundCertificateType::Precommit => rv(e.enter_round) == rv(r) + 1 && k == VoteType::Precommit },
        forall|i: int| 0 <= i < e.certificate.round_signatures@.len() ==> {
            let g = #[trigger] e.certificate.round_signatures@[i];
            g.vote_type == k && g.value_id == NilOrVal::Val(id) && s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(k), c.height, rv(r), Some(id), g.address))
        },
        forall|a: Ctx::Address| #[trigger] p(a) ==> round_signers::<Ctx>(e.certificate)(a),
    ensures justifies::<Ctx>(c, s, e),
{
    lemma_power_mono(c.vals, p, round_signers::<Ctx>(e.certificate));
}

impl<Ctx: Context> Driver<Ctx> {
    /// Create a new `Driver` instance for the given height.
    ///
    /// Called when consensus is started and initialized with the first height.
    /// Re-initialization for subsequent heights is done using `move_to_height()`.
    // [port, T9]
    pub fn new(ctx: Ctx, height: Ctx::Height, validator_set: Ctx::ValidatorSet, address: Ctx::Address, threshold_params: ThresholdParams,
        Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>) -> (r: Self)
        requires standard(threshold_params),
        ensures begun::<Ctx>(r, height, validator_set, address, proposer), r.ctx == ctx, r.threshold_params == threshold_params,
    {
        let proposal_keeper = ProposalKeeper::new();
        let vote_keeper = VoteKeeper::new(validator_set.clone(), threshold_params);
        let ghost me = Me::<Sh<Ctx>> { addr: address, height, vals: powers(validator_set.vals()), proposer };
        let round_state = RoundState::new(height, Round::Nil);
        let tracked log = new_log::<Sh<Ctx>>(me);

        let r = Self {
            ctx,
            address,
            threshold_params,
            validator_set,
            proposal_keeper,
            vote_keeper,
            round_state,
            proposer: None,
            pending_inputs: Vec::new(),
            last_prevote: None,
            last_precommit: None,
            round_certificate: None,
            log: Tracked(log),
            orderly: Ghost(true),
        };
        proof { lemma_begun::<Ctx>(r); }
        r
    }

    /// Reset votes, round state, pending input and move to new height with the given validator set.
    // [port, T9]
    pub fn move_to_height(&mut self, height: Ctx::Height, validator_set: Ctx::ValidatorSet, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>)
        requires standard(old(self).threshold_params),
        ensures
            begun::<Ctx>(*self, height, validator_set, old(self).address, proposer),
            self.ctx == old(self).ctx, self.threshold_params == old(self).threshold_params,
    {
        // Update the validator set
        self.validator_set = validator_set.clone();
        self.proposer = None;

        let ghost me = Me::<Sh<Ctx>> { addr: self.address, height, vals: powers(validator_set.vals()), proposer };

        // Reset the vote keeper
        let vote_keeper = VoteKeeper::new(validator_set, self.threshold_params);
        self.vote_keeper = vote_keeper;

        // Reset the round state
        let round_state = RoundState::new(height, Round::Nil);
        self.round_state = round_state;
        self.round_certificate = None;

        // Reset the proposal keeper
        let proposal_keeper = ProposalKeeper::new();
        self.proposal_keeper = proposal_keeper;

        // Reset additional internal state
        self.pending_inputs = Vec::new();
        self.last_prevote = None;
        self.last_precommit = None;

        // Another height is another instance, with a log of its own.
        let tracked log = new_log::<Sh<Ctx>>(me);
        self.log = Tracked(log);
        self.orderly = Ghost(true);
        proof { lemma_begun::<Ctx>(*self); }
    }

    /// Return the height of the consensus.
    // [port, T1]
    pub fn height(&self) -> (r: Ctx::Height)
        ensures r == self.round_state.height,
    { self.round_state.height.clone() }

    /// Return the current round we are at.
    pub fn round(&self) -> (r: Round)
        ensures r == self.round_state.round,
    { self.round_state.round }

    /// Return the current step within the round we are at.
    pub fn step(&self) -> (r: Step)
        ensures r == self.round_state.step,
    { self.round_state.step }

    /// Returns true if the current step is propose.
    pub fn step_is_propose(&self) -> (b: bool)
        ensures b == (self.round_state.step == Step::Propose),
    { self.round_state.step == Step::Propose }

    /// Returns true if the current step is prevote.
    pub fn step_is_prevote(&self) -> (b: bool)
        ensures b == (self.round_state.step == Step::Prevote),
    { self.round_state.step == Step::Prevote }

    /// Returns true if the current step is precommit.
    pub fn step_is_precommit(&self) -> (b: bool)
        ensures b == (self.round_state.step == Step::Precommit),
    { self.round_state.step == Step::Precommit }

    /// Returns true if the current step is commit.
    pub fn step_is_commit(&self) -> (b: bool)
        ensures b == (self.round_state.step == Step::Commit),
    { self.round_state.step == Step::Commit }

    /// Return the valid value (the value for which we saw a polka) for the current round, if any.
    pub fn valid_value(&self) -> (r: Option<&RoundValue<Ctx::Value>>)
        ensures match r { Some(v) => self.round_state.valid == Some(*v), None => self.round_state.valid is None },
    { self.round_state.valid.as_ref() }

    /// Return a reference to the votekeper
    pub fn votes(&self) -> (r: &VoteKeeper<Ctx>)
        ensures *r == self.vote_keeper,
    { &self.vote_keeper }

    /// [port, T10] `votes_mut().detect_equivocation(vote)`, the one use the host makes of the mutable reference that
    /// upstream's `votes_mut` lends.
    pub fn detect_vote_equivocation(&mut self, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
        requires old(self).wf(),
        ensures
            self.wf(), vote_compared::<Ctx>(*old(self), vote, *self, r),
    {
        let r = self.vote_keeper.detect_equivocation(vote);
        proof { lemma_evidence_only::<Ctx>(*old(self), *self); }
        r
    }

    /// Return precommits for the given round and value from the vote keeper
    // [port, T6, T8, T9]
    pub fn restore_precommits(&self, round: Round, value_id: &ValueId<Ctx>) -> (r: Vec<SignedVote<Ctx>>)
        requires self.wf(),
        ensures r@ == self.vote_keeper.kv(round).filter(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*value_id))),
    {
        match self.vote_keeper.per_round(round) {
            Some(per_round) => per_round.precommits_for_value(value_id),
            None => {
                let r: Vec<SignedVote<Ctx>> = Vec::new();
                proof { reveal(Seq::filter); assert(r@ =~= self.vote_keeper.kv(round).filter(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*value_id)))); }
                r
            },
        }
    }

    /// Return a reference to the proposal keeper
    pub fn proposals(&self) -> (r: &ProposalKeeper<Ctx>)
        ensures *r == self.proposal_keeper,
    { &self.proposal_keeper }

    /// Return the state for the current round.
    pub fn round_state(&self) -> (r: &RoundState<Ctx>)
        ensures *r == self.round_state,
    { &self.round_state }

    /// Return the round and value of the decided proposal
    // [port, T8]
    pub fn decided_value(&self) -> (r: Option<(Round, Ctx::Value)>)
        ensures r == (match self.round_state.decision { Some(d) => Some((d.round, d.value)), None => None }),
    {
        match self.round_state.decision.as_ref() {
            Some(decision) => Some((decision.round, decision.value.clone())),
            None => None,
        }
    }

    /// Return the address of the node.
    pub fn address(&self) -> (r: &Ctx::Address)
        ensures *r == self.address,
    { &self.address }

    /// Return the validator set for this height.
    pub fn validator_set(&self) -> (r: &Ctx::ValidatorSet)
        ensures *r == self.validator_set,
    { &self.validator_set }

    /// Return the proposer address for the current round, if any.
    pub fn proposer_address(&self) -> (r: Option<&Ctx::Address>)
        ensures match r { Some(p) => self.proposer == Some(*p), None => self.proposer is None },
    { self.proposer.as_ref() }

    /// Remove and return recorded evidence of proposal equivocation.
    pub fn take_proposal_evidence(&mut self) -> (r: proposal_keeper::EvidenceMap<Ctx>)
        requires old(self).wf(),
        ensures
            self.wf(), proposal_evidence_taken::<Ctx>(*old(self), *self, r),
    {
        let r = self.proposal_keeper.take_evidence();
        proof { lemma_evidence_only::<Ctx>(*old(self), *self); }
        r
    }

    /// Record a pair of equivocating proposals as evidence in the proposal keeper.
    ///
    /// Used by upstream layers that detect equivocation but filter the conflicting proposal
    /// before it reaches the normal proposal-handling path.
    /// Returns whether the evidence pair was newly retained.
    pub fn record_proposal_evidence(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), proposals_recorded::<Ctx>(*old(self), existing, conflicting, *self, r),
    {
        let r = self.proposal_keeper.record_evidence(existing, conflicting);
        proof { lemma_evidence_only::<Ctx>(*old(self), *self); }
        r
    }

    /// Remove and return recorded evidence of vote equivocation.
    pub fn take_vote_evidence(&mut self) -> (r: VoteEvidenceMap<Ctx>)
        requires old(self).wf(),
        ensures
            self.wf(), vote_evidence_taken::<Ctx>(*old(self), *self, r),
    {
        let r = self.vote_keeper.take_evidence();
        proof { lemma_evidence_only::<Ctx>(*old(self), *self); }
        r
    }

    /// Return the proposer for the current round.
    // [port, T8]
    pub fn get_proposer(&self) -> (r: Result<&Validator<Ctx::Address>, Error<Ctx>>)
        ensures match r {
            Ok(v) => self.live() && self.proposer == Some(v.address) && self.validator_set.vals().contains(*v),
            Err(e) => !self.live() && e == no_proposer::<Ctx>(*self),
        },
    {
        proof { lemma_powers::<Ctx::Address, Ctx::ValidatorSet>(&self.validator_set); }
        if let Some(proposer) = &self.proposer {
            let ghost p = powers(self.validator_set.vals());
            match self.validator_set.get_by_address(proposer) {
                Some(v) => {
                    proof {
                        let i = choose|i: int| 0 <= i < self.validator_set.vals().len() && self.validator_set.vals()[i] == *v;
                        assert(p[i].0 == *proposer);
                    }
                    Ok(v)
                },
                None => Err(Error::ProposerNotFound(proposer.clone())),
            }
        } else {
            Err(Error::NoProposer(self.height(), self.round()))
        }
    }

    /// Get the extended commit certificate for the given round and value id.
    pub fn commit_certificate(&self, round: Round, value_id: &ValueId<Ctx>) -> (r: Option<&ExtendedCommitCertificate<Ctx>>)
        requires self.vote_keeper.wf(),
        ensures match r {
            Some(c) => self.vote_keeper.commit_certificates.spec_get(round) == Some(*c) && c.value_id == *value_id,
            None => !certified::<Ctx>(self.vote_keeper, round, *value_id),
        },
    { self.vote_keeper.commit_certificate(round, value_id) }

    /// Get the polka certificate at the current height for the specified round and value, if it exists
    pub fn polka_certificate(&self, round: Round, value_id: &ValueId<Ctx>) -> (r: Option<&PolkaCertificate<Ctx>>)
        requires self.vote_keeper.wf(),
        ensures match r {
            Some(c) => self.vote_keeper.polka(round) == Some(*c) && c.value_id == *value_id,
            None => self.vote_keeper.polka(round) matches Some(c) ==> c.value_id != *value_id,
        },
    { self.vote_keeper.polka_certificate(round, value_id) }

    /// Return all pending inputs, as pairs (round, round input).
    // [port, T9]
    pub fn pending_inputs(&self) -> (r: &Vec<(Round, RoundInput<Ctx>)>)
        ensures *r == self.pending_inputs,
    { &self.pending_inputs }

    /// Return the last issued prevote, if any.
    pub fn last_prevote(&self) -> (r: Option<&Vote<Ctx>>)
        ensures match r { Some(v) => self.last_prevote == Some(*v), None => self.last_prevote is None },
    { self.last_prevote.as_ref() }

    /// Return the last issued prevote, if any.
    pub fn last_precommit(&self) -> (r: Option<&Vote<Ctx>>)
        ensures match r { Some(v) => self.last_precommit == Some(*v), None => self.last_precommit is None },
    { self.last_precommit.as_ref() }

    /// Get the round certificate for the current round.
    pub fn round_certificate(&self) -> (r: Option<&EnterRoundCertificate<Ctx>>)
        ensures match r { Some(e) => self.round_certificate == Some(*e), None => self.round_certificate is None },
    { self.round_certificate.as_ref() }

    /// Returns the proposal and its validity for the given round and value_id, if any.
    pub fn proposal_and_validity_for_round_and_value(&self, round: Round, value_id: ValueId<Ctx>) -> (r: Option<&(SignedProposal<Ctx>, Validity)>)
        requires self.proposal_keeper.wf(),
        ensures match r { Some(x) => first_for::<Ctx>(self.proposal_keeper, round, value_id) == Some(*x), None => first_for::<Ctx>(self.proposal_keeper, round, value_id) is None },
    { self.proposal_keeper.get_proposal_and_validity_for_round_and_value(round, value_id) }

    /// Returns a valid proposal for the given round and value_id, if any.
    pub fn valid_proposal_for_round_and_value(&self, round: Round, value_id: ValueId<Ctx>) -> (r: Option<&SignedProposal<Ctx>>)
        requires self.proposal_keeper.wf(),
        ensures match r {
            Some(p) => first_for::<Ctx>(self.proposal_keeper, round, value_id) == Some((*p, Validity::Valid)),
            None => first_for::<Ctx>(self.proposal_keeper, round, value_id) matches Some(x) ==> x.1 != Validity::Valid,
        },
    {
        if let Some((proposal, validity)) = self.proposal_and_validity_for_round_and_value(round, value_id) {
            if validity.is_valid() {
                return Some(proposal);
            }
        }
        None
    }

    /// Returns the proposals and their validities for the given round, if any.
    // [port, T9]
    pub fn proposals_and_validities_for_round(&self, round: Round) -> (r: Vec<(SignedProposal<Ctx>, Validity)>)
        requires self.proposal_keeper.wf(),
        ensures r@ == self.proposal_keeper.props(round),
    { self.proposal_keeper.get_proposals_and_validities_for_round(round) }

    /// Store the last vote that we have cast
    // [port, T11]
    fn set_last_vote_cast(&mut self, vote: &Vote<Ctx>)
        requires vote.height == old(self).round_state.height,
        ensures
            *self == (Driver::<Ctx> { last_prevote: self.last_prevote, last_precommit: self.last_precommit, ..*old(self) }),
            self.last_prevote == (if vote.round == old(self).round_state.round && vote.typ == VoteType::Prevote { Some(*vote) } else { old(self).last_prevote }),
            self.last_precommit == (if vote.round == old(self).round_state.round && vote.typ == VoteType::Precommit { Some(*vote) } else { old(self).last_precommit }),
    {
        assert(vote.height == self.round_state.height);

        if vote.round() == self.round() {
            match vote.vote_type() {
                VoteType::Prevote => self.last_prevote = Some(vote.clone()),
                VoteType::Precommit => self.last_precommit = Some(vote.clone()),
            }
        }
    }

    /// Process the given input, returning the outputs to be broadcast to the network.
    // [port, T4, T8, T9]
    pub fn process(&mut self, msg: Input<Ctx>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
        requires old(self).wf(), host_ok::<Ctx>(*old(self), msg),
        ensures self.wf(), processed::<Ctx>(*old(self), msg, *self, r),
    {
        let ghost d0 = *self;
        let ghost m = msg;
        let ghost h = d0.round_state.height;
        self.orderly = Ghost(if refusal::<Ctx>(d0, m) is None { d0.orderly@ && in_order::<Ctx>(d0, m) } else { d0.orderly@ });
        let ghost d00 = *self;
        proof { lemma_ready::<Ctx>(d0, d00, m); }

        let applied = self.apply(msg);
        proof {
            lemma_same_start::<Ctx>(d0, d00, m, *self);
            if refusal::<Ctx>(d0, m) is None {
                assert(work::<Ctx>(*self) == initial_work::<Ctx>(d0, m, *self));
                if self.pending_inputs@.len() == 0 {
                    assert(position::<Ctx>(self.round_state) == target::<Ctx>(d0, m, *self));
                }
            }
        }
        let round_output = match applied {
            Ok(Some(msg)) => msg,
            Ok(None) => {
                let none: Vec<Output<Ctx>> = Vec::new();
                proof {
                    lemma_no_todo::<Ctx>(self.pending_inputs@);
                    let xs = Seq::<t::Out<Sh<Ctx>>>::empty();
                    lemma_exactly_none::<Ctx>(h);
                    assert(none@ =~= Seq::empty());
                    assert(exactly::<Ctx>(h, none@, xs));
                    assert(self.handed() == d0.handed() + xs);
                    let more = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, *self, more);
                    lemma_prompt::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@));
                    lemma_worked_off::<Ctx>(d0, *self, m);
                    lemma_processed::<Ctx>(d0, m, *self, Ok(none), more, xs);
                }
                return Ok(none);
            },
            Err(e) => {
                proof { if refusal::<Ctx>(d0, m) is None { lemma_no_todo::<Ctx>(self.pending_inputs@); lemma_prompt::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@)); lemma_worked_off::<Ctx>(d0, *self, m); } }
                return Err(e);
            },
        };

        let mut outputs: Vec<Output<Ctx>> = Vec::new();
        let ghost mut more = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, *self, more);
        let ghost mut xs = out_v::<Ctx>(round_output);
        let ghost go = round_output;

        // Lift the round state machine output to one or more driver outputs
        let ghost d1 = *self;
        assert(remembers::<Ctx>(d0, outputs@, d1));
        self.lift_output(round_output, &mut outputs);
        proof {
            lemma_lifted::<Ctx>(d1, *self, d0, m, more);
            lemma_raise::<Ctx>(d1, go);
            assert(outputs@ =~= raise_all::<Ctx>(h, xs));
        }

        // Apply the pending inputs, if any, and lift their outputs
        while !(self.pending_inputs.len() == 0)
            invariant
                h == d0.round_state.height, refusal::<Ctx>(d0, m) is None,
                going::<Ctx>(d0, m, *self, more, xs, outputs@, h),
                finish::<Ctx>(books::<Ctx>(*self), work::<Ctx>(*self)) == target::<Ctx>(d0, m, *self),
                self.owes(todo_of::<Ctx>(self.pending_inputs@), d0.past()), prompt_but::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@)),
            decreases 4 - rank(self.round_state.step), self.pending_inputs@.len(),
        {
            let ghost q0 = rank(self.round_state.step);
            let ghost dl = *self;
            let new_pending = replace(&mut self.pending_inputs, Vec::new());
            let ghost np = new_pending@;
            let ghost b = books::<Ctx>(dl);
            let ghost end = batch::<Ctx>(b, (position::<Ctx>(dl.round_state), Seq::empty()), np);
            proof {
                assert(self.me() == dl.me() && self.st() == dl.st());
                assert(self.pending_inputs@ =~= Seq::empty());
                assert(np.skip(0) =~= np);
                lemma_no_todo::<Ctx>(self.pending_inputs@);
                assert(with_pending::<Ctx>(todo_of::<Ctx>(np.skip(0)), *self) =~= todo_of::<Ctx>(np)) by { assert(np.skip(0) =~= np); }
                assert(kept::<Ctx>(d0, m, *self));
                assert(new_rules::<Ctx>(d0, m, *self, more));
            }
            for x in it: new_pending
                invariant
                    h == d0.round_state.height, refusal::<Ctx>(d0, m) is None, new_pending@ == np,
                    going::<Ctx>(d0, m, *self, more, xs, outputs@, h),
                    books::<Ctx>(*self) == b, target::<Ctx>(d0, m, *self) == target::<Ctx>(d0, m, dl),
                    end == batch::<Ctx>(b, work::<Ctx>(*self), np.skip(it.index())),
                    self.owes(with_pending::<Ctx>(todo_of::<Ctx>(np.skip(it.index())), *self), d0.past()),
                    prompt_but::<Ctx>(d0, m, *self, with_pending::<Ctx>(todo_of::<Ctx>(np.skip(it.index())), *self)),
                    forall|j: int| 0 <= j < np.len() ==> grounded::<Ctx>(self.me(), self.st(), #[trigger] np[j]),
                    forall|x: Due<Ctx>| #[trigger] self.pending_inputs@.contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
                    q0 <= rank(self.round_state.step), self.pending_inputs@.len() > 0 ==> q0 < rank(self.round_state.step),
            {
                let ghost i = it.index();
                let ghost d = x;
                assert(d == np[i]);
                let (round, input) = x;
                let ghost da = *self;
                let ghost l = with_pending::<Ctx>(todo_of::<Ctx>(np.skip(i)), da);
                let ghost rest = todo_of::<Ctx>(np.skip(i + 1));
                proof {
                    lemma_may_no_panic::<Ctx>(da, d, false);
                    lemma_held_keepers::<Ctx>(da);
                }
                let fed_output = self.apply_input(round, input, Ghost(false));
                let ghost db = *self;
                proof {
                    assert forall|y: Due<Ctx>| #[trigger] l.contains(y) implies y == d || with_pending::<Ctx>(rest, da).contains(y) by {
                        if np.skip(i).contains(y) {
                            let j = choose|j: int| 0 <= j < np.skip(i).len() && np.skip(i)[j] == y;
                            if j > 0 { assert(np.skip(i + 1)[j - 1] == y); }
                        }
                    }
                    lemma_batch_step::<Ctx>(da, d, db, fed_output, np, i);
                    lemma_feed_owes::<Ctx>(da, db, d, false, fed_output, l, rest, d0.past());
                    lemma_prompt_fed::<Ctx>(d0, m, da, db, d, fed_output, l, with_pending::<Ctx>(rest, db));
                    lemma_going::<Ctx>(d0, m, da, db, d, more, xs, outputs@, h, fed_output, q0);
                    more = more + step_rules::<Ctx>(da, d, false);
                    assert forall|j: int| 0 <= j < np.len() implies grounded::<Ctx>(self.me(), self.st(), #[trigger] np[j]) by {
                        lemma_grounded_more::<Ctx>(da.me(), da.st(), db.st(), np[j]);
                    }
                }
                match fed_output {
                    Err(e) => {
                        proof { assert(false); }
                        return Err(e);
                    },
                    Ok(None) => {
                        proof { assert(xs + Seq::<t::Out<Sh<Ctx>>>::empty() =~= xs); }
                    },
                    Ok(Some(output)) => {
                        let ghost o = output;
                        let ghost before = outputs@;
                        self.lift_output(output, &mut outputs);
                        proof {
                            lemma_raise::<Ctx>(db, o);
                            lemma_exactly_add::<Ctx>(h, before, xs, raise_all::<Ctx>(h, out_v::<Ctx>(o)), out_v::<Ctx>(o));
                            xs = xs + out_v::<Ctx>(o);
                            lemma_lifted::<Ctx>(db, *self, d0, m, more);
                        }
                    },
                }
                assert(self.pending_inputs@ == db.pending_inputs@);
            }
            proof {
                assert(np.skip(np.len() as int) =~= Seq::empty());
                assert(end == work::<Ctx>(*self));
                lemma_batch_end::<Ctx>(b, work::<Ctx>(dl), end);
                lemma_no_todo::<Ctx>(np.skip(np.len() as int));
                assert(with_pending::<Ctx>(todo_of::<Ctx>(np.skip(np.len() as int)), *self) =~= todo_of::<Ctx>(self.pending_inputs@));
            }
        }
        proof {
            lemma_no_todo::<Ctx>(self.pending_inputs@);
            lemma_prompt::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@));
            lemma_worked_off::<Ctx>(d0, *self, m);
            lemma_processed::<Ctx>(d0, m, *self, Ok(outputs), more, xs);
        }

        Ok(outputs)
    }

    /// Convert the output of the round state machine to the output type of the driver.
    fn lift_output(&mut self, round_output: RoundOutput<Ctx>, outputs: &mut Vec<Output<Ctx>>)
        requires old(self).held(), old(self).live(), liftable::<Ctx>(*old(self), round_output),
        ensures
            self.held(),
            *self == (Driver::<Ctx> { last_prevote: self.last_prevote, last_precommit: self.last_precommit, ..*old(self) }),
            outputs@ == old(outputs)@ + raise_all::<Ctx>(old(self).round_state.height, out_v::<Ctx>(round_output)),
            forall|d0: Driver<Ctx>| #[trigger] remembers::<Ctx>(d0, old(outputs)@, *old(self)) ==> remembers::<Ctx>(d0, outputs@, *self),
    {
        proof { lemma_raise::<Ctx>(*self, round_output); }
        let ghost o0 = outputs@;
        match round_output {
            RoundOutput::NewRound(round) => { outputs.push(Output::NewRound(self.height(), round)); },

            RoundOutput::Proposal(proposal) => { outputs.push(Output::Propose(proposal)); },

            RoundOutput::Vote(vote) => { self.lift_vote_output(vote, outputs); },

            RoundOutput::ScheduleTimeout(timeout) => { outputs.push(Output::ScheduleTimeout(timeout)); },

            RoundOutput::GetValueAndScheduleTimeout(height, round, timeout) => {
                outputs.push(Output::ScheduleTimeout(timeout));
                outputs.push(Output::GetValue(height, round, timeout));
            }

            RoundOutput::Decision(round, proposal) => { outputs.push(Output::Decide(round, proposal)); },
        }
        assert(outputs@ =~= o0 + raise_all::<Ctx>(old(self).round_state.height, out_v::<Ctx>(round_output)));
        proof {
            assert(outputs@.drop_last() =~= o0 || (round_output is GetValueAndScheduleTimeout && outputs@.drop_last().drop_last() =~= o0));
            reveal_with_fuel(last_cast, 3);
        }
    }

    /// Hands out the vote, unless it goes against one already cast: never so here, as `castable` says.
    // [port, T1, T8]
    fn lift_vote_output(&mut self, vote: Vote<Ctx>, outputs: &mut Vec<Output<Ctx>>)
        requires old(self).held(), old(self).live(), castable::<Ctx>(*old(self), vote),
        ensures
            self.held(),
            *self == (Driver::<Ctx> { last_prevote: self.last_prevote, last_precommit: self.last_precommit, ..*old(self) }),
            outputs@ == old(outputs)@.push(Output::Vote(vote)),
            self.last_prevote == (if vote.typ == VoteType::Prevote { Some(vote) } else { old(self).last_prevote }),
            self.last_precommit == (if vote.typ == VoteType::Precommit { Some(vote) } else { old(self).last_precommit }),
    {
        if !vote.validator_address().eq(self.address()) {
            return;
        }

        // Only cast a vote if any of the following is true:
        // - We have not voted yet
        // - That vote is for a higher height than our last vote
        // - That vote is for a higher round than our last vote
        // - That vote is the same as our last vote
        // Precommits have the additional constraint that the value must match the valid value
        let can_vote = match vote.vote_type() {
            VoteType::Prevote => match self.last_prevote.as_ref() {
                None => true,
                Some(prev) => prev.height().lt(vote.height()) || prev.round().lt(&vote.round()) || prev.eq(&vote),
            },
            VoteType::Precommit => {
                let good_precommit = match self.last_precommit.as_ref() {
                    None => true,
                    Some(prev) => prev.height().lt(vote.height()) || prev.round().lt(&vote.round()) || prev.eq(&vote),
                };
                let match_valid = match self.round_state.valid.as_ref() {
                    None => true,
                    Some(valid) => {
                        if let NilOrVal::Val(value_id) = vote.value() {
                            valid.value.id().eq(value_id)
                        } else {
                            true
                        }
                    },
                };
                good_precommit && match_valid
            }
        };

        if can_vote {
            self.set_last_vote_cast(&vote);
            outputs.push(Output::Vote(vote));
        }
    }

    /// Apply the given input to the state machine, returning the output, if any.
    fn apply(&mut self, input: Input<Ctx>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), input),
        ensures applied_ok::<Ctx>(*old(self), input, *self, r),
    {
        match input {
            Input::CommitCertificate(certificate) => self.apply_commit_certificate(certificate),
            Input::PolkaCertificate(certificate) => self.apply_polka_certificate(certificate),
            Input::NewRound(height, round, proposer) => self.apply_new_round(height, round, proposer),
            Input::ProposeValue(round, value) => self.apply_propose_value(round, value),
            Input::Proposal(proposal, validity) => self.apply_proposal(proposal, validity),
            Input::Vote(vote) => self.apply_vote(vote),
            Input::TimeoutElapsed(timeout) => self.apply_timeout(timeout),
            Input::SyncDecision(proposal) => self.apply_decide_on_sync(proposal),
        }
    }

    // [port, T1]
    fn apply_commit_certificate(&mut self, certificate: ExtendedCommitCertificate<Ctx>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::CommitCertificate(certificate)),
        ensures applied_ok::<Ctx>(*old(self), Input::CommitCertificate(certificate), *self, r),
    {
        if !self.height().eq(&certificate.height) {
            return Err(Error::InvalidCertificateHeight { certificate_height: certificate.height.clone(), consensus_height: self.height() });
        }

        let round = certificate.round;
        let ghost d0 = *self;
        let ghost cert = certificate;
        let ghost msg = Input::<Ctx>::CommitCertificate(certificate);
        proof {
            // the certificate's votes are received
            hear::<Ctx>(self.log.borrow_mut(), d0, certificate.spec_votes());
        }
        let ghost dh = *self;

        // A commit certificate for a future round contains 2f+1 precommits,
        // which is more than enough to justify entering that round (f+1 suffices).
        // Store it as a round certificate now, before the mux consumes the certificate,
        // so that a SkipRound transition has a proper justification.
        if self.round().lt(&round) {
            self.store_round_certificate_from_commit_certificate(&certificate);
            proof {
                lemma_commit_votes::<Ctx>(cert);
                lemma_certificate_justifies::<Ctx>(d0.me(), dh.st(), cert.spec_votes(), commit_signers::<Ctx>(cert), VoteType::Precommit, round, cert.value_id, self.round_certificate->Some_0);
            }
        }
        let ghost dr = *self;
        proof { assert(dr.me() == dh.me() && dr.st() == dh.st()); assert(dr.held()); lemma_held_keepers::<Ctx>(dr); }

        let round_input = self.store_and_multiplex_commit_certificate(certificate);
        let ghost dm = *self;
        let ghost d = (round, round_input);
        proof { lemma_commit_fit::<Ctx>(d0, dh, dr, dm, cert, d); }
        let r = self.apply_input(round, round_input, Ghost(false));
        proof { lemma_applied::<Ctx>(d0, msg, dm, d, false, *self, *self, r); }
        r
    }

    // [port, T1]
    fn apply_polka_certificate(&mut self, certificate: PolkaCertificate<Ctx>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::PolkaCertificate(certificate)),
        ensures applied_ok::<Ctx>(*old(self), Input::PolkaCertificate(certificate), *self, r),
    {
        if !self.height().eq(&certificate.height) {
            return Err(Error::InvalidCertificateHeight { certificate_height: certificate.height.clone(), consensus_height: self.height() });
        }

        let ghost d0 = *self;
        let ghost cert = certificate;
        let ghost msg = Input::<Ctx>::PolkaCertificate(certificate);
        proof {
            // the certificate's votes are received
            hear::<Ctx>(self.log.borrow_mut(), d0, certificate.spec_votes());
        }
        let ghost dh = *self;

        // Store the Skip round certificate before the mux consumes the polka certificate,
        // so the SkipRound transition has justification.
        if self.round().lt(&certificate.round) {
            self.store_round_certificate_from_polka_certificate(&certificate);
            proof {
                lemma_polka_votes::<Ctx>(cert);
                lemma_certificate_justifies::<Ctx>(d0.me(), dh.st(), cert.spec_votes(), polka_signers::<Ctx>(cert), VoteType::Prevote, cert.round, cert.value_id, self.round_certificate->Some_0);
            }
        }
        let ghost dr = *self;
        proof { assert(dr.me() == dh.me() && dr.st() == dh.st()); assert(dr.held()); lemma_held_keepers::<Ctx>(dr); }

        let picked = self.store_and_multiplex_polka_certificate(certificate);
        let ghost dm = *self;
        proof { lemma_polka_fit::<Ctx>(d0, dh, dr, dm, cert, picked); }
        match picked {
            Some((input_round, round_input)) => {
                let ghost d = (input_round, round_input);
                let r = self.apply_input(input_round, round_input, Ghost(false));
                proof { lemma_applied::<Ctx>(d0, msg, dm, d, false, *self, *self, r); }
                r
            },
            None => {
                proof { lemma_applied_none::<Ctx>(d0, msg, dm); }
                Ok(None)
            },
        }
    }

    // [port, T1]
    fn apply_new_round(&mut self, height: Ctx::Height, round: Round, proposer: Ctx::Address) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::NewRound(height, round, proposer)),
        ensures applied_ok::<Ctx>(*old(self), Input::NewRound(height, round, proposer), *self, r),
    {
        let ghost d0 = *self;
        let ghost msg = Input::<Ctx>::NewRound(height, round, proposer);
        if self.height().eq(&height) {
            // If it's a new round for same height, just reset the round, keep the valid and locked values
            self.round_state.round = round;
        } else {
            self.round_state = RoundState::new(height, round);
        }

        // Update the proposer for the new round
        self.proposer = Some(proposer);

        let ghost dm = *self;
        let ghost d = (round, RoundInput::<Ctx>::NewRound(round));
        proof {
            assert(dm.me() == d0.me() && dm.st() == d0.st());
            assert(dm.held());
            assert(dm.followed() =~= d0.followed() + received::<Ctx>(msg));
            assert(dm.heard() =~= d0.heard() + messages::<Ctx>(msg));
            assert(taken::<Ctx>(d0, msg, dm));
            assert(may::<Ctx>(dm, d, false));
            // the round has not begun: of what applies, a decision and a later round alone do not wait for it
            if dm.live() { lemma_told::<Ctx>(d0.past(), dm.round_state, one::<Ctx>(d)); }
            reveal(amounts_to);
            assert(dm.owes(one::<Ctx>(d), d0.past()));
            lemma_may_no_panic::<Ctx>(dm, d, false);
            lemma_held_keepers::<Ctx>(dm);
        }
        let r = self.apply_input(round, RoundInput::NewRound(round), Ghost(false));
        // R1. A failed lookup changes the visible round without starting a
        // round in the log. The host checks replies against the latter.
        proof {
            if !member(d0.me().vals, proposer) && round == Round::Some(1)
                && d0.st().step == n::Step::Propose && d0.st().round == 0 && !d0.st().asked {
                assert(r == Err::<Option<RoundOutput<Ctx>>, Error<Ctx>>(Error::ProposerNotFound(proposer)));
                assert(self.st() == d0.st());
                assert(self.round_state.step == Step::Propose && self.round_state.round == Round::Some(1));
                assert forall|v: Ctx::Value| !(#[trigger] host_ok::<Ctx>(*self, Input::ProposeValue(Round::Some(0), v))) by {}
                assert forall|v: Ctx::Value| #[trigger] host_ok::<Ctx>(*self, Input::ProposeValue(Round::Some(1), v)) by {}
            }
        }
        proof { lemma_applied::<Ctx>(d0, msg, dm, d, false, *self, *self, r); }
        r
    }

    fn apply_propose_value(&mut self, round: Round, value: Ctx::Value) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::ProposeValue(round, value)),
        ensures applied_ok::<Ctx>(*old(self), Input::ProposeValue(round, value), *self, r),
    {
        let ghost d0 = *self;
        let ghost d = (round, RoundInput::<Ctx>::ProposeValue(value));
        proof { lemma_host_input::<Ctx>(d0, Input::ProposeValue(round, value), d, false); }
        let r = self.apply_input(round, RoundInput::ProposeValue(value), Ghost(false));
        proof { lemma_applied::<Ctx>(d0, Input::ProposeValue(round, value), d0, d, false, *self, *self, r); }
        r
    }

    // [port, T1]
    fn apply_proposal(&mut self, proposal: SignedProposal<Ctx>, validity: Validity) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::Proposal(proposal, validity)),
        ensures applied_ok::<Ctx>(*old(self), Input::Proposal(proposal, validity), *self, r),
    {
        if !self.height().eq(proposal.message.height()) {
            return Err(Error::InvalidProposalHeight { proposal_height: proposal.message.height().clone(), consensus_height: self.height() });
        }

        let round = proposal.message.round();
        let ghost d0 = *self;
        let ghost msg = Input::<Ctx>::Proposal(proposal, validity);
        proof { hear_proposal::<Ctx>(self.log.borrow_mut(), d0, proposal, validity); }
        let ghost dr = *self;
        proof { lemma_held_keepers::<Ctx>(dr); }

        let picked = self.store_and_multiplex_proposal(proposal, validity);
        let ghost dm = *self;
        proof { lemma_proposal_taken::<Ctx>(d0, dr, dm, proposal, validity, picked); }

        match picked {
            Some(round_input) => {
                let ghost d = (round, round_input);
                proof { lemma_held_keepers::<Ctx>(dm); lemma_proposal_fit::<Ctx>(d0, dm, proposal, validity, round_input); }
                let r = self.apply_input(round, round_input, Ghost(false));
                proof { lemma_fit_applied::<Ctx>(d0, msg, dm, d, *self, r); }
                r
            },
            None => {
                proof { lemma_applied_none::<Ctx>(d0, msg, dm); }
                Ok(None)
            },
        }
    }

    // [port, T1, T8]
    fn apply_vote(&mut self, vote: SignedVote<Ctx>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::Vote(vote)),
        ensures applied_ok::<Ctx>(*old(self), Input::Vote(vote), *self, r),
    {
        if !self.height().eq(vote.message.height()) {
            proof { lemma_vote_refused::<Ctx>(*self, vote); }
            return Err(Error::InvalidVoteHeight { vote_height: vote.message.height().clone(), consensus_height: self.height() });
        }

        proof { lemma_vote_ready::<Ctx>(*self, vote); lemma_vote_sender::<Ctx>(*self, vote); }
        if self.validator_set.get_by_address(vote.message.validator_address()).is_none() {
            assert(!listed::<Ctx>(*self, vote.message.validator_address));
            return Err(Error::ValidatorNotFound(vote.message.validator_address().clone()));
        }

        assert(listed::<Ctx>(*self, vote.message.validator_address));

        let vote_round = vote.message.round();
        let this_round = self.round();
        let ghost d0 = *self;
        let ghost v = vote;
        let ghost msg = Input::<Ctx>::Vote(vote);
        proof {
            // the vote is received
            hear::<Ctx>(self.log.borrow_mut(), d0, seq![vote]);
        }
        let ghost dh = *self;

        let kept_output = self.vote_keeper.apply_vote(vote, this_round);
        let ghost dk = *self;
        proof { lemma_vote_taken::<Ctx>(d0, dh, dk, v, kept_output); }
        let output = match kept_output {
            Some(output) => output,
            None => {
                proof { lemma_applied_none::<Ctx>(d0, msg, dk); }
                return Ok(None);
            },
        };

        match &output {
            // Only store PrecommitAny certificates for the current round:
            // - Lower round PrecommitAny is ignored
            // - Higher round PrecommitAny cannot occur because receiving 2f+1
            //   Precommit votes for a higher round would first generate a SkipRound certificate,
            //   advancing the node to that round before the PrecommitAny is processed
            VKOutput::PrecommitAny if this_round == vote_round => {
                self.store_precommit_any_round_certificate(vote_round);
            }
            VKOutput::SkipRound(round) => {
                self.store_skip_round_certificate(*round);
            }
            // For future rounds, PrecommitValue may have taken priority over SkipRound
            // in the vote keeper. Store the skip round certificate here so it's available
            // if the mux falls back to SkipRound (e.g. no valid proposal).
            VKOutput::PrecommitValue(_) if this_round.lt(&vote_round) => {
                self.store_skip_round_certificate(vote_round);
            }
            _ => (),
        }
        let ghost dm = *self;
        let ghost o = output;
        proof {
            assert(dm == (Driver::<Ctx> { round_certificate: dm.round_certificate, ..dk }) && dm.held() && restamped::<Ctx>(d0, dm));
            assert(vote_applied::<Ctx>(d0.vote_keeper, dm.vote_keeper, v, d0.round_state.round, false, kept_output));
            assert(stamped::<Ctx>(d0, msg, dm));
            lemma_held_keepers::<Ctx>(dm);
        }

        let (input_round, round_input) = self.multiplex_vote_threshold(output, vote_round);

        if matches!(round_input, RoundInput::NoInput) {
            proof { lemma_threshold_input::<Ctx>(dm.proposal_keeper, dm.round_state, o, vote_round); }
            assert(false);
            return Ok(None);
        }

        let ghost d = (input_round, round_input);
        proof { lemma_vote_fit::<Ctx>(d0, dh, dk, dm, v, o, d); lemma_fits::<Ctx>(d0, msg, dm, d); }
        let r = self.apply_input(input_round, round_input, Ghost(false));
        proof { lemma_fit_applied::<Ctx>(d0, msg, dm, d, *self, r); }
        r
    }

    // [port, T1, T8, T9, T11]
    fn store_precommit_any_round_certificate(&mut self, vote_round: Round)
        requires
            old(self).held(), rv(vote_round) < u32::MAX,
            reached_any::<Ctx>(old(self).vote_keeper, vote_round, VoteType::Precommit),
        ensures
            *self == (Driver::<Ctx> { round_certificate: self.round_certificate, ..*old(self) }), self.held(),
            made_of::<Ctx>(self.round_certificate, old(self).round_state.height, after(vote_round), vote_round, RoundCertificateType::Precommit,
                old(self).vote_keeper.kv(vote_round).filter(is_precommit::<Ctx>())),
            of_votes::<Ctx>(self.round_certificate, old(self).round_state.height, after(vote_round), vote_round, RoundCertificateType::Precommit, old(self).vote_keeper.kv(vote_round)),
    {
        proof { lemma_powers::<Ctx::Address, Ctx::ValidatorSet>(&self.validator_set); }
        let ghost kv = self.vote_keeper.kv(vote_round);
        let ghost vals = self.vote_keeper.vals();
        // Without votes for the round upstream panics: excluded here.
        assert(kv.len() > 0) by { if kv.len() == 0 { lemma_power_none(vals, voted::<Ctx>(kv, VoteType::Precommit)); } }
        let per_round = self.vote_keeper.per_round(vote_round).unwrap();

        let received = per_round.received_votes();
        let ghost p = is_precommit::<Ctx>();
        let mut precommits: Vec<SignedVote<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < received.len()
            invariant 0 <= i <= received@.len(), received@ == kv, p == is_precommit::<Ctx>(), precommits@ == kv.take(i as int).filter(p),
            decreases received@.len() - i,
        {
            proof {
                assert(kv.take(i + 1).drop_last() =~= kv.take(i as int));
                assert(kv.take(i + 1).last() == kv[i as int]);
                reveal(Seq::filter);
            }
            if received[i].message.vote_type() == VoteType::Precommit { precommits.push(received[i].clone()); }
            i += 1;
        }
        assert(kv.take(i as int) =~= kv);
        let ghost votes = precommits@;

        self.round_certificate = Some(EnterRoundCertificate::new_from_votes(
            self.height(),
            vote_round.increment(),
            vote_round,
            RoundCertificateType::Precommit,
            precommits,
        ));
        proof {
            let c = self.me();
            assert(c == old(self).me() && self.st() == old(self).st());
            lemma_filtered::<Ctx>(kv, p);
            assert forall|a: Ctx::Address| #[trigger] voted::<Ctx>(kv, VoteType::Precommit)(a) implies exists|j: int| 0 <= j < votes.len() && (#[trigger] votes[j]).message.validator_address == a by {
                let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], VoteType::Precommit, a);
                assert(p(kv[j]) && kv.contains(kv[j]));
                assert(votes.contains(kv[j]));
                let m = choose|m: int| 0 <= m < votes.len() && votes[m] == kv[j];
                assert(votes[m].message.validator_address == a);
            }
            lemma_made_justifies::<Ctx>(c, self.vote_keeper, self.st(), self.round_certificate->Some_0, after(vote_round), vote_round, RoundCertificateType::Precommit, votes, voted::<Ctx>(kv, VoteType::Precommit));
            self.vote_keeper.lemma_kv(vote_round);
            lemma_of_votes::<Ctx>(self.round_certificate, c.height, after(vote_round), vote_round, RoundCertificateType::Precommit, kv, votes);
        }
    }

    // [port, T1, T5, T8, T9, T11]
    fn store_skip_round_certificate(&mut self, vote_round: Round)
        requires old(self).held(), skips::<Ctx>(old(self).vote_keeper.vals(), old(self).vote_keeper.kv(vote_round)),
        ensures
            *self == (Driver::<Ctx> { round_certificate: self.round_certificate, ..*old(self) }), self.held(),
            made_of::<Ctx>(self.round_certificate, old(self).round_state.height, vote_round, vote_round, RoundCertificateType::Skip,
                first_each::<Ctx>(old(self).vote_keeper.kv(vote_round))),
            of_votes::<Ctx>(self.round_certificate, old(self).round_state.height, vote_round, vote_round, RoundCertificateType::Skip, old(self).vote_keeper.kv(vote_round)),
    {
        proof { lemma_powers::<Ctx::Address, Ctx::ValidatorSet>(&self.validator_set); }
        let ghost kv = self.vote_keeper.kv(vote_round);
        let ghost vals = self.vote_keeper.vals();
        // Without votes for the round upstream panics: excluded here.
        assert(kv.len() > 0) by { if kv.len() == 0 { lemma_power_none(vals, seen::<Ctx>(kv)); } }
        let per_round = self.vote_keeper.per_round(vote_round).unwrap();

        // NOTE: We include all received votes even though only f+1 are needed
        // for a Skip round certificate. Could be trimmed if needed.
        let mut seen_addresses: super::super::map::VecSet<Ctx::Address> = super::super::map::VecSet::new();
        let received = per_round.received_votes();
        let mut skip_votes: Vec<SignedVote<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < received.len()
            invariant
                0 <= i <= received@.len(), received@ == kv, skip_votes@ == first_each::<Ctx>(kv.take(i as int)),
                forall|a: Ctx::Address| #[trigger] seen_addresses.has(a) == seen::<Ctx>(kv.take(i as int))(a),
            decreases received@.len() - i,
        {
            let ghost k = kv.take(i as int);
            let ghost k1 = kv.take(i + 1);
            let ghost a0 = kv[i as int].message.validator_address;
            proof {
                assert(k1.drop_last() =~= k);
                assert(k1.last() == kv[i as int]);
                assert(seen_addresses.has(a0) == seen::<Ctx>(k)(a0));
            }
            if seen_addresses.insert(received[i].message.validator_address().clone()) { skip_votes.push(received[i].clone()); }
            i += 1;
            proof {
                assert forall|a: Ctx::Address| #[trigger] seen_addresses.has(a) == seen::<Ctx>(k1)(a) by {
                    if seen::<Ctx>(k)(a) {
                        let j = choose|j: int| 0 <= j < k.len() && (#[trigger] k[j]).message.validator_address == a;
                        assert(k1[j].message.validator_address == a);
                    }
                    if a == a0 { assert(k1[k1.len() - 1].message.validator_address == a); }
                    if seen::<Ctx>(k1)(a) {
                        let j = choose|j: int| 0 <= j < k1.len() && (#[trigger] k1[j]).message.validator_address == a;
                        if j < k.len() { assert(k[j].message.validator_address == a); }
                    }
                }
            }
        }
        assert(kv.take(i as int) =~= kv);
        let ghost votes = skip_votes@;

        self.round_certificate = Some(EnterRoundCertificate::new_from_votes(
            self.height(),
            vote_round,
            vote_round,
            RoundCertificateType::Skip,
            skip_votes,
        ));
        proof {
            let c = self.me();
            assert(c == old(self).me() && self.st() == old(self).st());
            lemma_first_each::<Ctx>(kv);
            assert forall|a: Ctx::Address| #[trigger] seen::<Ctx>(kv)(a) implies exists|j: int| 0 <= j < votes.len() && (#[trigger] votes[j]).message.validator_address == a by {
                assert(seen::<Ctx>(votes)(a));
            }
            lemma_made_justifies::<Ctx>(c, self.vote_keeper, self.st(), self.round_certificate->Some_0, vote_round, vote_round, RoundCertificateType::Skip, votes, seen::<Ctx>(kv));
            self.vote_keeper.lemma_kv(vote_round);
            lemma_of_votes::<Ctx>(self.round_certificate, c.height, vote_round, vote_round, RoundCertificateType::Skip, kv, votes);
        }
    }

    fn store_round_certificate_from_commit_certificate(&mut self, certificate: &ExtendedCommitCertificate<Ctx>)
        ensures
            *self == (Driver::<Ctx> { round_certificate: self.round_certificate, ..*old(self) }),
            from_commit::<Ctx>(self.round_certificate, *certificate, RoundCertificateType::Skip, certificate.round),
    {
        // NOTE: We include all 2f+1 signatures from the commit certificate even though
        // only f+1 are needed for a Skip round certificate. Could be trimmed if needed.
        let commit_certificate = certificate.trim_vote_extensions();
        self.round_certificate = Some(EnterRoundCertificate::from_commit_certificate(
            &commit_certificate,
            RoundCertificateType::Skip,
            certificate.round,
        ));
        assert(self.round_certificate->Some_0.certificate.round_signatures@ =~= commit_sigs::<Ctx>(*certificate));
    }

    // [port, T1, T8, T9]
    fn store_round_certificate_from_polka_certificate(&mut self, certificate: &PolkaCertificate<Ctx>)
        ensures
            *self == (Driver::<Ctx> { round_certificate: self.round_certificate, ..*old(self) }),
            from_polka::<Ctx>(self.round_certificate, *certificate),
    {
        let mut round_signatures: Vec<RoundSignature<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < certificate.polka_signatures.len()
            invariant 0 <= i <= certificate.polka_signatures@.len(), round_signatures@ == polka_sigs::<Ctx>(*certificate).take(i as int),
            decreases certificate.polka_signatures@.len() - i,
        {
            let ps = &certificate.polka_signatures[i];
            round_signatures.push(RoundSignature::new(
                VoteType::Prevote,
                NilOrVal::Val(certificate.value_id.clone()),
                ps.address.clone(),
                ps.signature.clone(),
            ));
            i += 1;
            assert(round_signatures@ =~= polka_sigs::<Ctx>(*certificate).take(i as int));
        }
        assert(polka_sigs::<Ctx>(*certificate).take(i as int) =~= polka_sigs::<Ctx>(*certificate));

        self.round_certificate = Some(EnterRoundCertificate {
            certificate: RoundCertificate {
                height: certificate.height.clone(),
                round: certificate.round,
                cert_type: RoundCertificateType::Skip,
                round_signatures,
            },
            enter_round: certificate.round,
        });
    }

    /// Ensure a precommit round certificate is stored for the given round.
    ///
    /// Called when TimeoutPrecommit fires and no round certificate exists yet.
    /// Looks for evidence of 2f+1 precommits in:
    ///  1. The vote keeper (individual precommit votes), or
    ///  2. A stored commit certificate for the round.
    // [port, T8]
    fn ensure_precommit_round_certificate(&mut self, round: Round)
        requires old(self).held(), rv(round) < u32::MAX,
        ensures
            *self == (Driver::<Ctx> { round_certificate: self.round_certificate, ..*old(self) }), self.held(),
            if reached_any::<Ctx>(old(self).vote_keeper, round, VoteType::Precommit) {
                of_votes::<Ctx>(self.round_certificate, old(self).round_state.height, after(round), round, RoundCertificateType::Precommit, old(self).vote_keeper.kv(round))
            } else {
                match old(self).vote_keeper.commit_certificates.spec_get(round) {
                    Some(x) => from_commit::<Ctx>(self.round_certificate, x, RoundCertificateType::Precommit, after(round)),
                    None => self.round_certificate == old(self).round_certificate,
                }
            },
    {
        // Try the vote keeper first: if we have 2f+1 precommits from individual votes
        if self.vote_keeper.is_threshold_met(&round, VoteType::Precommit, Threshold::Any) {
            self.store_precommit_any_round_certificate(round);
            return;
        }

        // Otherwise, try a stored commit certificate for this round
        if let Some(cert) = self.vote_keeper.commit_certificate_for_round(round) {
            let commit_certificate = cert.trim_vote_extensions();
            let ghost x = *cert;
            let e = EnterRoundCertificate::from_commit_certificate(
                &commit_certificate,
                RoundCertificateType::Precommit,
                cert.round.increment(),
            );
            self.round_certificate = Some(e);
            assert(e.certificate.round_signatures@ =~= commit_sigs::<Ctx>(x));
            proof { lemma_stored_justifies::<Ctx>(*old(self), round, x, e); }
        }
    }

    // [port, T8]
    fn apply_timeout(&mut self, timeout: Timeout) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::TimeoutElapsed(timeout)),
        ensures applied_ok::<Ctx>(*old(self), Input::TimeoutElapsed(timeout), *self, r),
    {
        let ghost d0 = *self;
        let ghost msg = Input::<Ctx>::TimeoutElapsed(timeout);
        let input: RoundInput<Ctx> = match timeout.kind {
            TimeoutKind::Propose => RoundInput::TimeoutPropose,
            TimeoutKind::Prevote => RoundInput::TimeoutPrevote,
            TimeoutKind::Precommit => RoundInput::TimeoutPrecommit,

            // The driver never receives these events, so we can just ignore them.
            TimeoutKind::Rebroadcast => {
                proof { lemma_ignored::<Ctx>(d0, msg); }
                return Ok(None);
            },
            TimeoutKind::FinalizeHeight(_) => {
                proof { lemma_ignored::<Ctx>(d0, msg); }
                return Ok(None);
            },
        };

        let ghost d = (timeout.round, input);
        proof { lemma_host_input::<Ctx>(d0, msg, d, false); }
        let fed_output = self.apply_input(timeout.round, input, Ghost(false));
        let ghost d1 = *self;
        let output = match fed_output {
            Ok(output) => output,
            Err(e) => {
                proof { lemma_applied::<Ctx>(d0, msg, d0, d, false, d1, d1, fed_output); }
                return Err(e);
            },
        };

        // If a precommit timeout caused the state machine to advance to a new
        // round, ensure a precommit round certificate justifying that round is
        // stored.
        if matches!(timeout.kind, TimeoutKind::Precommit) {
            if let Some(RoundOutput::NewRound(new_round)) = output.as_ref() {
                let needs_refresh = match self.round_certificate.as_ref() {
                    None => true,
                    Some(cert) => cert.enter_round != *new_round,
                };
                if needs_refresh {
                    self.ensure_precommit_round_certificate(timeout.round);
                }
            }
        }

        proof {
            assert(self.me() == d1.me() && self.st() == d1.st());
            lemma_applied::<Ctx>(d0, msg, d0, d, false, d1, *self, fed_output);
        }
        Ok(output)
    }

    /// Apply a sync decision using the provided unsigned proposal.
    ///
    /// This is used when we receive a value and commit certificate from sync.
    /// The certificate must already be stored in the driver (from earlier processing).
    /// We use the normal state machine decision path with `ProposalAndPrecommitValue`.
    // [port, T1, T8]
    fn apply_decide_on_sync(&mut self, proposal: Proposal<Ctx>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires ready::<Ctx>(*old(self), Input::SyncDecision(proposal)),
        ensures applied_ok::<Ctx>(*old(self), Input::SyncDecision(proposal), *self, r),
    {
        let round = proposal.round();
        let value_id = proposal.value().id();

        // The certificate should already be stored - it was looked up by the caller
        // in on_proposed_value before calling SyncDecision
        let certificate = match self.commit_certificate(round, &value_id) {
            Some(certificate) => certificate,
            None => { return Err(Error::CertificateNotFound { round, value_id }); },
        };

        // Sanity check: certificate height should match
        // [port, T7] upstream's `debug_assert_eq!`; it holds
        assert(certificate.height == self.round_state.height);

        // Go through the state machine with ProposalAndPrecommitValue
        // This will trigger L49 and produce a Decision output
        let ghost d0 = *self;
        let ghost msg = Input::<Ctx>::SyncDecision(proposal);
        let ghost d = (round, RoundInput::<Ctx>::ProposalAndPrecommitValue(proposal));
        proof { lemma_host_input::<Ctx>(d0, msg, d, true); }
        let r = self.apply_input(round, RoundInput::ProposalAndPrecommitValue(proposal), Ghost(true));
        proof { lemma_applied::<Ctx>(d0, msg, d0, d, true, *self, *self, r); }
        r
    }

    /// Apply the input, update the state.
    // [port, T8]
    fn apply_input(&mut self, input_round: Round, input: RoundInput<Ctx>, Ghost(peer): Ghost<bool>) -> (r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
        requires old(self).keepers_ok(), no_panic::<Ctx>(*old(self), (input_round, input)),
        ensures
            fed::<Ctx>(*old(self), *self, (input_round, input), r),
            old(self).held() && may::<Ctx>(*old(self), (input_round, input), peer) ==> noted::<Ctx>(*old(self), *self, (input_round, input), peer, r),
    {
        let ghost d0 = *self;
        let ghost d = (input_round, input);
        // All fallible work MUST happen before `with_round_state`: that
        // helper's closure cannot `?` out, so nothing between the take and
        // the replace can leave `round_state` at its default.
        let proposer_address = match self.get_proposer() {
            Ok(proposer) => proposer.address().clone(),
            Err(e) => {
                assert(d0.followed() + step_rules::<Ctx>(d0, d, peer) =~= d0.followed());
                assert(d0.handed() + Seq::<t::Out<Sh<Ctx>>>::empty() =~= d0.handed());
                return Err(e);
            },
        };

        let (previous_step, output) = self.with_round_state(|ctx: &Ctx, address: &Ctx::Address, round_state: RoundState<Ctx>| -> (r: (RoundState<Ctx>, (Step, Option<RoundOutput<Ctx>>)))
            requires applies::<Ctx>(round_state, input_round, input),
            ensures ({
                let nx = next_of::<Ctx>(round_state, *address, proposer_address, input_round, input);
                &&& r.0 == (RoundState::<Ctx> { scheduled_timeouts: r.0.scheduled_timeouts, ..nx.s })
                &&& timers_v(r.0.scheduled_timeouts) == nx.timers
                &&& r.1.0 == round_state.step && r.1.1 == nx.out
            })
        {
            let previous_step = round_state.step;
            let info = Info::new(input_round, address, &proposer_address);
            let transition = round_state.apply(ctx, &info, input);
            (transition.next_state, (previous_step, transition.output))
        });

        if previous_step != self.round_state.step && self.round_state.step != Step::Unstarted {
            assert(self.round_state.height == d0.round_state.height);
            let pending_inputs = self.multiplex_step_change(input_round);

            self.pending_inputs = pending_inputs;
        }

        proof {
            if d0.held() && may::<Ctx>(d0, d, peer) {
                let d1 = *self;
                note::<Ctx>(self.log.borrow_mut(), d0, d1, d, peer);
                assert(self.log@ == self.log@);
            }
        }
        Ok(output)
    }

    /// Atomically transition `round_state` via the given infallible closure.
    ///
    /// The closure's signature forces the caller to return a replacement
    /// `RoundState`; there is no way to `?` out of it, so `round_state` can
    /// never be left at its `Default::default()` value, which can be inconsistent.
    /// Any fallible work
    /// must therefore be done before calling this helper, where an early
    /// return is safe.
    // [port, T4, T8, T9]
    fn with_round_state<T, F: FnOnce(&Ctx, &Ctx::Address, RoundState<Ctx>) -> (RoundState<Ctx>, T)>(&mut self, f: F) -> (t: T)
        requires f.requires((&old(self).ctx, &old(self).address, old(self).round_state)),
        ensures
            f.ensures((&old(self).ctx, &old(self).address, old(self).round_state), (self.round_state, t)),
            *self == (Driver::<Ctx> { round_state: self.round_state, ..*old(self) }),
    {
        let taken = replace(&mut self.round_state, RoundState::default());
        let (new_state, result) = f(&self.ctx, &self.address, taken);
        self.round_state = new_state;
        result
    }
}



} // verus!
