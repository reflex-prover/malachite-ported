//! Independent selection and control-state replay. Only the comparison lemmas
//! read executable state. The predictions use the height configuration and
//! host inputs, including refusals and the individual votes of certificates.
use vstd::prelude::*;
use super::types::*;
use super::view::*;
use super::driver::claims::*;
use super::driver::driver::Driver;
use super::driver::model::*;
use super::driver::proposal_keeper::*;
use super::driver::feed::fed;
use super::driver::input::Input;
use super::driver::error::Error;
use super::state_machine::state::{State as RoundState, Step};
use super::state_machine::state_machine::{next_of, after};
use super::state_machine::input::Input as RoundInput;
use super::state_machine::output::Output as RoundOutput;
use super::votekeeper::tally::*;
use super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds};
use crate::protocol::Tendermint::node::Me;

verus! {

/// Only these fields affect the action selected for a new input.
pub struct Position {
    pub round: Round,
    pub step: Step,
    pub decided: bool,
}

#[verifier::reject_recursive_types(Ctx)]
pub struct Book<Ctx: Context> {
    pub vals: Seq<(Ctx::Address, nat)>,
    pub votes: spec_fn(Round) -> Seq<SignedVote<Ctx>>,
    pub props: spec_fn(Round) -> Props<Ctx>,
    pub commit: spec_fn(Round) -> Option<ExtendedCommitCertificate<Ctx>>,
}

/// The keeper counts more than two thirds of the voting power behind `id`.
pub open spec fn ref_reached<Ctx: Context>(b: Book<Ctx>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> bool {
    two_thirds(b.vals, tally::<Ctx>(b.vals, (b.votes)(r), k, id))
}

/// The keeper counts more than two thirds of the voting power behind anything.
pub open spec fn ref_reached_any<Ctx: Context>(b: Book<Ctx>, r: Round, k: VoteType) -> bool {
    two_thirds(b.vals, tally_any::<Ctx>(b.vals, (b.votes)(r), k))
}

/// The keeper holds a commit certificate of that round for that value.
pub open spec fn ref_certified<Ctx: Context>(b: Book<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    (b.commit)(r) matches Some(c) && c.value_id == id
}

/// The first stored proposal of the round for this id.
pub open spec fn ref_first_for<Ctx: Context>(b: Book<Ctx>, r: Round, id: ValueId<Ctx>) -> Option<(SignedProposal<Ctx>, Validity)> {
    let i = place_id::<Ctx>((b.props)(r), id);
    if i >= 0 { Some((b.props)(r)[i]) } else { None }
}

/// The polka the proposal names is there, of an earlier round.
pub open spec fn ref_has_previous<Ctx: Context>(b: Book<Ctx>, rs: Position, p: Proposal<Ctx>) -> bool {
    &&& rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(rs.round)
    &&& ref_reached::<Ctx>(b, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p)))
}

/// `multiplex_proposal`
pub open spec fn ref_mux_prop<Ctx: Context>(b: Book<Ctx>, rs: Position, p: Proposal<Ctx>, ok: Validity) -> Option<RoundInput<Ctx>> {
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
}

/// `multiplex_vote_threshold`
pub open spec fn ref_mux_threshold<Ctx: Context>(b: Book<Ctx>, rs: Position, th: VKOutput<ValueId<Ctx>>, r: Round) -> Due<Ctx> {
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
}

/// `store_and_multiplex_commit_certificate`, after storing
pub open spec fn ref_mux_commit<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, id: ValueId<Ctx>) -> RoundInput<Ctx> {
    match ref_first_for::<Ctx>(b, r, id) {
        Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::PrecommitAny },
    }
}

/// `store_and_multiplex_polka_certificate`, after storing
pub open spec fn ref_mux_polka<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, id: ValueId<Ctx>) -> Option<Due<Ctx>> {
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
}

/// What a stored proposal amounts to after a step change.
pub open spec fn ref_mux_each<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, x: (SignedProposal<Ctx>, Validity)) -> Option<Due<Ctx>> {
    let p = x.0.message;
    match rs.step {
        Step::Propose => match ref_mux_prop::<Ctx>(b, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },
        Step::Prevote => if ref_reached::<Ctx>(b, r, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))) {
            Some(ref_mux_threshold::<Ctx>(b, rs, VKOutput::PolkaValue(pid::<Ctx>(p)), r))
        } else { None },
        _ => None,
    }
}

pub open spec fn ref_mux_all<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round, ps: Props<Ctx>) -> Seq<Due<Ctx>>
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else {
        let d = ref_mux_all::<Ctx>(b, rs, r, ps.drop_last());
        match ref_mux_each::<Ctx>(b, rs, r, ps.last()) { Some(x) => d.push(x), None => d }
    }
}

/// `find_non_value_threshold`
pub open spec fn ref_non_value<Ctx: Context>(b: Book<Ctx>, r: Round) -> Seq<VKOutput<ValueId<Ctx>>> {
    let a = if ref_reached::<Ctx>(b, r, VoteType::Prevote, NilOrVal::Nil) { seq![VKOutput::<ValueId<Ctx>>::PolkaNil] }
        else if ref_reached_any::<Ctx>(b, r, VoteType::Prevote) { seq![VKOutput::<ValueId<Ctx>>::PolkaAny] }
        else { Seq::empty() };
    if ref_reached_any::<Ctx>(b, r, VoteType::Precommit) { a.push(VKOutput::PrecommitAny) } else { a }
}

/// `multiplex_step_change`
pub open spec fn ref_mux_step<Ctx: Context>(b: Book<Ctx>, rs: Position, r: Round) -> Seq<Due<Ctx>> {
    ref_mux_all::<Ctx>(b, rs, r, (b.props)(r)) + ref_non_value::<Ctx>(b, r).map_values(|th: VKOutput<ValueId<Ctx>>| ref_mux_threshold::<Ctx>(b, rs, th, r))
}

/// The rules that can change the round, the step or decision presence.
/// Timer bits, locks, valid values and emitted messages never select these fields.
pub open spec fn advance<Ctx: Context>(s: Position, d: Due<Ctx>) -> Position {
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
}

/// When a step changes, re-evaluate the stored proposals and non-value thresholds.
/// The new work replaces any earlier work pending for the next pass.
pub type Work<Ctx> = (Position, Seq<Due<Ctx>>);

pub open spec fn feed_one<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>, d: Due<Ctx>) -> Work<Ctx> {
    let next = advance::<Ctx>(w.0, d);
    let pending = if next.step != w.0.step && next.step != Step::Unstarted {
        ref_mux_step::<Ctx>(b, next, d.0)
    } else { w.1 };
    (next, pending)
}

pub open spec fn batch<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>, rest: Seq<Due<Ctx>>) -> Work<Ctx>
    decreases rest.len(),
{
    if rest.len() == 0 { w } else { batch::<Ctx>(b, feed_one::<Ctx>(b, w, rest[0]), rest.skip(1)) }
}

/// Every further nonempty batch starts at a strictly higher step. The proof
/// at the loop exit rules out the fallback for executions of the driver.
pub open spec fn finish<Ctx: Context>(b: Book<Ctx>, w: Work<Ctx>) -> Position
    decreases 4 - rank(w.0.step),
{
    if w.1.len() == 0 { w.0 } else {
        let next = batch::<Ctx>(b, (w.0, Seq::empty()), w.1);
        if rank(next.0.step) > rank(w.0.step) { finish::<Ctx>(b, next) } else { next.0 }
    }
}

pub open spec fn starting<Ctx: Context>(b: Book<Ctx>, s: Position, live: bool, due: Option<Due<Ctx>>) -> Work<Ctx> {
    let w = (s, Seq::<Due<Ctx>>::empty());
    match due { Some(d) if live => feed_one::<Ctx>(b, w, d), _ => w }
}

// The concrete side of the comparison.
pub open spec fn position<Ctx: Context>(s: RoundState<Ctx>) -> Position {
    Position { round: s.round, step: s.step, decided: s.decision is Some }
}

pub open spec fn contents<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>) -> Book<Ctx> {
    Book { vals: vk.vals(), votes: |q: Round| vk.kv(q), props: |q: Round| pk.props(q), commit: |q: Round| vk.commit_certificates.spec_get(q) }
}

pub open spec fn books<Ctx: Context>(d: Driver<Ctx>) -> Book<Ctx> { contents::<Ctx>(d.vote_keeper, d.proposal_keeper) }

pub open spec fn work<Ctx: Context>(d: Driver<Ctx>) -> Work<Ctx> { (position::<Ctx>(d.round_state), d.pending_inputs@) }

pub open spec fn initial_work<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, d: Driver<Ctx>) -> Work<Ctx> {
    starting::<Ctx>(books::<Ctx>(d), position::<Ctx>(told::<Ctx>(a, m)), d.live(), amounts_to::<Ctx>(a, m))
}

pub open spec fn target<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, d: Driver<Ctx>) -> Position {
    finish::<Ctx>(books::<Ctx>(d), initial_work::<Ctx>(a, m, d))
}

proof fn lemma_each<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, s: RoundState<Ctx>, r: Round, ps: Props<Ctx>)
    ensures mux_all::<Ctx>(vk, pk, s, r, ps) == ref_mux_all::<Ctx>(contents::<Ctx>(vk, pk), position::<Ctx>(s), r, ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_each::<Ctx>(vk, pk, s, r, ps.drop_last());
        assert(mux_each::<Ctx>(vk, pk, s, r, ps.last()) == ref_mux_each::<Ctx>(contents::<Ctx>(vk, pk), position::<Ctx>(s), r, ps.last()));
    }
}

proof fn lemma_step<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, s: RoundState<Ctx>, r: Round)
    ensures mux_step::<Ctx>(vk, pk, s, r) == ref_mux_step::<Ctx>(contents::<Ctx>(vk, pk), position::<Ctx>(s), r),
{
    let b = contents::<Ctx>(vk, pk);
    lemma_each::<Ctx>(vk, pk, s, r, pk.props(r));
    assert(non_value::<Ctx>(vk, r) == ref_non_value::<Ctx>(b, r));
    assert((|th: VKOutput<ValueId<Ctx>>| mux_threshold::<Ctx>(pk, s, th, r)) =~=
        (|th: VKOutput<ValueId<Ctx>>| ref_mux_threshold::<Ctx>(b, position::<Ctx>(s), th, r)));
}

proof fn lemma_advance<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, who: Ctx::Address, d: Due<Ctx>)
    ensures position::<Ctx>(next_of::<Ctx>(s, me, who, d.0, d.1).s) == advance::<Ctx>(position::<Ctx>(s), d),
{
    match d.1 { _ => {} }
}

pub proof fn lemma_feed_one<Ctx: Context>(a: Driver<Ctx>, d: Due<Ctx>, z: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
    requires fed::<Ctx>(a, z, d, r), a.live(),
    ensures books::<Ctx>(a) == books::<Ctx>(z), work::<Ctx>(z) == feed_one::<Ctx>(books::<Ctx>(a), work::<Ctx>(a), d),
{
    lemma_advance::<Ctx>(a.round_state, a.address, a.proposer->Some_0, d);
    lemma_step::<Ctx>(a.vote_keeper, a.proposal_keeper, z.round_state, d.0);
}

pub proof fn lemma_start<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, t: Driver<Ctx>, d: Due<Ctx>, z: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>)
    requires t.round_state == told::<Ctx>(a, m), t.pending_inputs@.len() == 0, amounts_to::<Ctx>(a, m) == Some(d), fed::<Ctx>(t, z, d, r),
    ensures work::<Ctx>(z) == initial_work::<Ctx>(a, m, z),
{
    assert(t.pending_inputs@ =~= Seq::empty());
    if t.live() { lemma_feed_one::<Ctx>(t, d, z, r); }
}

pub proof fn lemma_batch_step<Ctx: Context>(a: Driver<Ctx>, d: Due<Ctx>, z: Driver<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>, xs: Seq<Due<Ctx>>, i: int)
    requires fed::<Ctx>(a, z, d, r), a.live(), 0 <= i < xs.len(), xs[i] == d,
    ensures books::<Ctx>(a) == books::<Ctx>(z),
        batch::<Ctx>(books::<Ctx>(a), work::<Ctx>(a), xs.skip(i)) == batch::<Ctx>(books::<Ctx>(z), work::<Ctx>(z), xs.skip(i + 1)),
{
    lemma_feed_one::<Ctx>(a, d, z, r);
    assert(xs.skip(i)[0] == d);
    assert(xs.skip(i).skip(1) =~= xs.skip(i + 1));
}

pub proof fn lemma_batch_end<Ctx: Context>(b: Book<Ctx>, start: Work<Ctx>, end: Work<Ctx>)
    requires start.1.len() > 0, end == batch::<Ctx>(b, (start.0, Seq::empty()), start.1),
        end.1.len() > 0 ==> rank(start.0.step) < rank(end.0.step),
    ensures finish::<Ctx>(b, start) == finish::<Ctx>(b, end),
{
}

} // verus!
