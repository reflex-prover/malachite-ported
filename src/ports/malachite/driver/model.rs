//! What the multiplexer picks, as functions of what the driver holds. The exec functions of `mux.rs` return exactly
//! these.
use vstd::prelude::*;
use super::super::types::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::state::{State as RoundState, Step, stepv};
use super::proposal_keeper::*;
use crate::protocol::Tendermint::node as n;

verus! {

/// An input for the state machine, and the round it is for.
pub type Due<Ctx> = (Round, RoundInput<Ctx>);

pub open spec fn rank(s: Step) -> int { n::rank(stepv(s)) }

/// The keeper counts more than two thirds of the voting power behind `id`.
pub open spec fn reached<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> bool {
    two_thirds(vk.vals(), tally::<Ctx>(vk.vals(), vk.kv(r), k, id))
}

/// The keeper counts more than two thirds of the voting power behind anything.
pub open spec fn reached_any<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, k: VoteType) -> bool {
    two_thirds(vk.vals(), tally_any::<Ctx>(vk.vals(), vk.kv(r), k))
}

/// The keeper holds a commit certificate of that round for that value.
pub open spec fn certified<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    vk.commit_certificates.spec_get(r) matches Some(c) && c.value_id == id
}

/// The id of a proposal's value.
pub open spec fn pid<Ctx: Context>(p: Proposal<Ctx>) -> ValueId<Ctx> { p.value.spec_id() }

/// The first stored proposal of the round for this id.
pub open spec fn first_for<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>) -> Option<(SignedProposal<Ctx>, Validity)> {
    let i = place_id::<Ctx>(pk.props(r), id);
    if i >= 0 { Some(pk.props(r)[i]) } else { None }
}

/// The polka the proposal names is there, of an earlier round.
pub open spec fn has_previous<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>) -> bool {
    &&& rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(rs.round)
    &&& reached::<Ctx>(vk, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p)))
}

/// `multiplex_proposal`
pub open spec fn mux_prop<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity) -> Option<RoundInput<Ctx>> {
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
}

/// `multiplex_vote_threshold`
pub open spec fn mux_threshold<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, th: VKOutput<ValueId<Ctx>>, r: Round) -> Due<Ctx> {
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
}

/// `store_and_multiplex_commit_certificate`, after storing
pub open spec fn mux_commit<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, id: ValueId<Ctx>) -> RoundInput<Ctx> {
    match first_for::<Ctx>(pk, r, id) {
        Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::PrecommitAny },
    }
}

/// `store_and_multiplex_polka_certificate`, after storing
pub open spec fn mux_polka<Ctx: Context>(pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, id: ValueId<Ctx>) -> Option<Due<Ctx>> {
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
}

/// What a stored proposal amounts to after a step change.
pub open spec fn mux_each<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, x: (SignedProposal<Ctx>, Validity)) -> Option<Due<Ctx>> {
    let p = x.0.message;
    match rs.step {
        Step::Propose => match mux_prop::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },
        Step::Prevote => if reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))) {
            Some(mux_threshold::<Ctx>(pk, rs, VKOutput::PolkaValue(pid::<Ctx>(p)), r))
        } else { None },
        _ => None,
    }
}

pub open spec fn mux_all<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, ps: Props<Ctx>) -> Seq<Due<Ctx>>
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else {
        let d = mux_all::<Ctx>(vk, pk, rs, r, ps.drop_last());
        match mux_each::<Ctx>(vk, pk, rs, r, ps.last()) { Some(x) => d.push(x), None => d }
    }
}

/// `find_non_value_threshold`
pub open spec fn non_value<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round) -> Seq<VKOutput<ValueId<Ctx>>> {
    let a = if reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil) { seq![VKOutput::<ValueId<Ctx>>::PolkaNil] }
        else if reached_any::<Ctx>(vk, r, VoteType::Prevote) { seq![VKOutput::<ValueId<Ctx>>::PolkaAny] }
        else { Seq::empty() };
    if reached_any::<Ctx>(vk, r, VoteType::Precommit) { a.push(VKOutput::PrecommitAny) } else { a }
}

/// `multiplex_step_change`
pub open spec fn mux_step<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round) -> Seq<Due<Ctx>> {
    mux_all::<Ctx>(vk, pk, rs, r, pk.props(r)) + non_value::<Ctx>(vk, r).map_values(|th: VKOutput<ValueId<Ctx>>| mux_threshold::<Ctx>(pk, rs, th, r))
}

/// Everything in `mux_all` comes from a stored proposal, and every stored proposal's input is there.
pub proof fn lemma_mux_all<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, ps: Props<Ctx>)
    ensures
        forall|j: int| 0 <= j < mux_all::<Ctx>(vk, pk, rs, r, ps).len() ==> exists|i: int| 0 <= i < ps.len()
            && #[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) == Some(#[trigger] mux_all::<Ctx>(vk, pk, rs, r, ps)[j]),
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) matches Some(x) ==> mux_all::<Ctx>(vk, pk, rs, r, ps).contains(x)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let d = ps.drop_last();
        let m = mux_all::<Ctx>(vk, pk, rs, r, d);
        let all = mux_all::<Ctx>(vk, pk, rs, r, ps);
        lemma_mux_all::<Ctx>(vk, pk, rs, r, d);
        assert forall|j: int| 0 <= j < all.len() implies exists|i: int| 0 <= i < ps.len() && #[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) == Some(#[trigger] all[j]) by {
            if j < m.len() {
                assert(all[j] == m[j]);
                let i = choose|i: int| 0 <= i < d.len() && #[trigger] mux_each::<Ctx>(vk, pk, rs, r, d[i]) == Some(m[j]);
                assert(d[i] == ps[i]);
            } else {
                assert(mux_each::<Ctx>(vk, pk, rs, r, ps[ps.len() - 1]) == Some(all[j]));
            }
        }
        assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) matches Some(x) ==> all.contains(x)) by {
            if let Some(x) = mux_each::<Ctx>(vk, pk, rs, r, ps[i]) {
                if i < d.len() {
                    assert(d[i] == ps[i]);
                    assert(m.contains(x));
                    let j = choose|j: int| 0 <= j < m.len() && m[j] == x;
                    assert(all[j] == x);
                } else {
                    assert(all[m.len() as int] == x);
                }
            }
        }
    }
}

} // verus!
