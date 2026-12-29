//! What an input makes possible is done within the call that brings it, whatever the host and the other validators did before.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied, says_of, backed, two_thirds};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::Output as RoundOutput;
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::output::*;
use super::error::Error;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::feed::*;
use super::driver::{Driver, taken};
use crate::protocol::Tendermint::types::{power, lemma_power_mono};

verus! {

/// Whether a stored proposal of the driver's round can be voted on: it names no polka (L22), or the polka it names is stored (L28).
pub open spec fn asked<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>) -> bool {
    exists|i: int| 0 <= i < pk.props(rs.round).len() && ready_for_vote::<Ctx>(vk, rs, (#[trigger] pk.props(rs.round)[i]).0.message)
}

/// What `prompt` says, but for the prevote after a round's beginning, for which an input may still be in `l`.
pub open spec fn prompt_but<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>, l: Todo<Ctx>) -> bool {
    let (rs0, rs1) = (d0.round_state, d1.round_state);
    &&& d0.live() ==> timely::<Ctx>(d0, d1) && heeded::<Ctx>(d0, msg, d1)
    &&& msg is NewRound && d1.live() && rs1.step == Step::Propose && asked::<Ctx>(d1.vote_keeper, d1.proposal_keeper, rs1) ==> w_prevote::<Ctx>(rs1, l)
}

/// What a stored input calls for is about to be fed to the state machine.
pub open spec fn called_for<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, l: Todo<Ctx>) -> bool {
    let (vk0, rs0) = (d0.vote_keeper, d0.round_state);
    d0.live() ==> {
        &&& !reached_any::<Ctx>(vk0, rs0.round, VoteType::Precommit) && reached_any::<Ctx>(dm.vote_keeper, rs0.round, VoteType::Precommit) ==> w_precommit_timer::<Ctx>(l, rs0.round)
        &&& (msg matches Input::Proposal(p, _) && p.message.round == rs0.round && rs0.step == Step::Propose && ready_for_vote::<Ctx>(vk0, rs0, p.message)) ==> w_prevote::<Ctx>(rs0, l)
    }
}

/// With nothing left to feed, all is done.
pub proof fn lemma_prompt<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>, l: Todo<Ctx>)
    requires prompt_but::<Ctx>(d0, msg, d1, l), d1.owes(l, d0.past()), forall|x: Due<Ctx>| !#[trigger] l.contains(x),
    ensures prompt::<Ctx>(d0, msg, d1),
{
    assert(l =~= ISet::empty());
}

/// Nothing to feed, because nothing was called for.
pub proof fn lemma_prompt_none<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, l: Todo<Ctx>)
    requires called_for::<Ctx>(d0, msg, dm, ISet::empty()), !(msg is NewRound),
    ensures prompt_but::<Ctx>(d0, msg, dm, l),
{
}

/// The input an input amounts to is fed.
pub proof fn lemma_prompt_first<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>, peer: bool, d1: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
    requires
        taken::<Ctx>(d0, msg, dm), may::<Ctx>(dm, d, peer), fed::<Ctx>(dm, d1, d, r), called_for::<Ctx>(d0, msg, dm, one::<Ctx>(d)),
        msg matches Input::NewRound(_, q, _) ==> d == (q, RoundInput::<Ctx>::NewRound(q)) && (dm.live() ==> dm.round_state.step == Step::Unstarted) && dm.vote_keeper == d0.vote_keeper,
    ensures prompt_but::<Ctx>(d0, msg, d1, todo_of::<Ctx>(d1.pending_inputs@)),
{
    let (rs0, rs1) = (d0.round_state, d1.round_state);
    lemma_timer_bit::<Ctx>(rs1);
    if d0.live() && !(msg is NewRound) {
        assert(dm.live());
        assert(dm.round_state == rs0);
    }
    if msg is NewRound && d1.live() && rs1.step == Step::Propose && asked::<Ctx>(d1.vote_keeper, d1.proposal_keeper, rs1) {
        assert(dm.live());
        let l = todo_of::<Ctx>(d1.pending_inputs@);
        assert(props_in::<Ctx>(dm.me(), dm.proposal_keeper, dm.st()));
        lemma_step_asks::<Ctx>(d1, l);
    }
}

/// When the propose step begins, an input for each proposal that can be voted on is found.
proof fn lemma_step_asks<Ctx: Context>(d: Driver<Ctx>, l: Todo<Ctx>)
    requires
        d.round_state.step == Step::Propose, d.round_state.round != Round::Nil, d.proposal_keeper.wf(),
        d.pending_inputs@ == mux_step::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state, d.round_state.round),
        l == todo_of::<Ctx>(d.pending_inputs@), asked::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state),
        forall|i: int| 0 <= i < d.proposal_keeper.props(d.round_state.round).len() ==> (#[trigger] d.proposal_keeper.props(d.round_state.round)[i]).0.message.round == d.round_state.round,
    ensures w_prevote::<Ctx>(d.round_state, l),
{
    let (vk, pk, rs) = (d.vote_keeper, d.proposal_keeper, d.round_state);
    let r = rs.round;
    let ps = pk.props(r);
    let i = choose|i: int| 0 <= i < pk.props(r).len() && ready_for_vote::<Ctx>(vk, rs, (#[trigger] pk.props(r)[i]).0.message);
    let a = mux_all::<Ctx>(vk, pk, rs, r, ps);
    lemma_mux_all::<Ctx>(vk, pk, rs, r, ps);
    assert(ps[i].0.message.round == r);
    let x = mux_each::<Ctx>(vk, pk, rs, r, ps[i]);
    assert(x is Some);
    assert(a.contains(x->Some_0));
    let j = choose|j: int| 0 <= j < a.len() && a[j] == x->Some_0;
    assert(d.pending_inputs@[j] == x->Some_0);
    assert(l.contains(x->Some_0));
}

/// An input that rests on what was received is fed: what was done stays done, and what waited is done or waits.
pub proof fn lemma_prompt_fed<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, da: Driver<Ctx>, db: Driver<Ctx>, d: Due<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>, l: Todo<Ctx>, l2: Todo<Ctx>)
    requires
        prompt_but::<Ctx>(d0, msg, da, l), da.held(), da.live(), grounded::<Ctx>(da.me(), da.st(), d), fed::<Ctx>(da, db, d, r),
        forall|x: Due<Ctx>| #[trigger] l.contains(x) && db.pending_inputs@ == da.pending_inputs@ ==> x == d || l2.contains(x),
    ensures prompt_but::<Ctx>(d0, msg, db, l2),
{
    let (ra, rb) = (da.round_state, db.round_state);
    lemma_timer_bit::<Ctx>(ra);
    lemma_timer_bit::<Ctx>(rb);
    assert(rb.round == ra.round);
    if msg is NewRound && rb.step == Step::Propose && asked::<Ctx>(db.vote_keeper, db.proposal_keeper, rb) {
        assert(ra.step == Step::Propose);
        let i = choose|i: int| 0 <= i < db.proposal_keeper.props(rb.round).len() && ready_for_vote::<Ctx>(db.vote_keeper, rb, (#[trigger] db.proposal_keeper.props(rb.round)[i]).0.message);
        assert(ready_for_vote::<Ctx>(da.vote_keeper, ra, da.proposal_keeper.props(ra.round)[i].0.message));
        assert(w_prevote::<Ctx>(ra, l));
        let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(ra, y));
        assert(y != d);
        assert(l2.contains(y));
        assert(y.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(rb, y));
    }
}

proof fn lemma_timer_bit<Ctx: Context>(rs: RoundState<Ctx>)
    ensures rs.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs.scheduled_timeouts).contains(crate::protocol::Tendermint::types::Clock::Precommit),
{
}

/// The precommit that completes two thirds in the driver's round is answered, and with an input that starts the timer or decides.
pub proof fn lemma_vote_calls<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, v: SignedVote<Ctx>, o: Option<VKOutput<ValueId<Ctx>>>)
    requires
        vk0.wf(), vote_applied::<Ctx>(vk0, vk1, v, rs.round, false, o),
        !reached_any::<Ctx>(vk0, rs.round, VoteType::Precommit), reached_any::<Ctx>(vk1, rs.round, VoteType::Precommit),
    ensures
        o matches Some(x) && ({
            let d = mux_threshold::<Ctx>(pk, rs, x, v.message.round);
            d.1 is ProposalAndPrecommitValue || (d.0 == rs.round && d.1 is PrecommitAny)
        }),
{
    let r = v.message.round;
    let vals = vk0.vals();
    let (kv, kv1) = (vk0.kv(rs.round), vk1.kv(rs.round));
    vk0.lemma_kv(rs.round);
    if r == rs.round { lemma_added::<Ctx>(kv, v, false); }
    if !(r == rs.round && v.message.typ == VoteType::Precommit && member(vals, v.message.validator_address) && !conflicts::<Ctx>(kv, v)) {
        assert forall|i: int| 0 <= i < vals.len() && voted::<Ctx>(kv1, VoteType::Precommit)((#[trigger] vals[i]).0) implies voted::<Ctx>(kv, VoteType::Precommit)(vals[i].0) by {}
        lemma_power_mono(vals, voted::<Ctx>(kv1, VoteType::Precommit), voted::<Ctx>(kv, VoteType::Precommit));
        assert(false);
    }
    let say = says_of::<Ctx>(vals, kv1, v, rs.round);
    assert(say is Some);
    if vk0.said(r, say->Some_0) {
        assert(backed::<Ctx>(vals, kv, r, say->Some_0));
        assert(false);
    }
}

/// A certificate's votes add no precommit unless it is a commit certificate for the driver's round, which is acted on at once.
pub proof fn lemma_commit_calls<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, id: ValueId<Ctx>)
    requires
        poured::<Ctx>(vk0, vk1, r, vs),
        !reached_any::<Ctx>(vk0, rs.round, VoteType::Precommit), reached_any::<Ctx>(vk1, rs.round, VoteType::Precommit),
    ensures r == rs.round, ({
        let i = mux_commit::<Ctx>(pk, rs, r, id);
        i is ProposalAndPrecommitValue || i is PrecommitAny
    }),
{
    if r != rs.round { assert(vk1.kv(rs.round) == vk0.kv(rs.round)); }
}

pub proof fn lemma_polka_calls<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, q: Round, r: Round, vs: Seq<SignedVote<Ctx>>, id: NilOrVal<ValueId<Ctx>>)
    requires poured::<Ctx>(vk0, vk1, r, vs), grown::<Ctx>(vk0, vk1, VoteType::Prevote, r, id, true),
    ensures reached_any::<Ctx>(vk1, q, VoteType::Precommit) ==> reached_any::<Ctx>(vk0, q, VoteType::Precommit),
{
    if r != q { assert(vk1.kv(q) == vk0.kv(q)); }
}

/// What the multiplexer makes of a proposal that can be voted on.
pub proof fn lemma_prop_calls<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity)
    requires rs.step == Step::Propose, p.round == rs.round, rs.round != Round::Nil, ready_for_vote::<Ctx>(vk, rs, p),
    ensures mux_prop::<Ctx>(vk, rs, p, ok) matches Some(x) && (x is ProposalAndPrecommitValue || prevotes::<Ctx>(rs, (rs.round, x))),
{
}

} // verus!
