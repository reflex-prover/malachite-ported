//! The driver leaves nothing undone: whatever rule its stored votes and proposals allow, it has followed, or the input
//! that follows it is still waiting.
//!
//! The claim is made for logs without two quorums in one round (`no_split`): see "Assumptions and omissions" in
//! docs/ghost-log/malachite/spec.md. A value's proposal is the first one stored for it in the round, with the verdict that came with it.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds, skips, says_of, vote_applied, threshold_of};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, lemma_power_mono, lemma_power_ext};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node};

verus! {

// ---------------------------------------------------------------
// Logs without two quorums
// ---------------------------------------------------------------

/// No round of votes has a quorum for two things.
pub open spec fn no_split<D: Dom>(c: Me<D>, s: Node<D>) -> bool {
    forall|k: t::Kind, r: int, a: Option<D::Id>, b: Option<D::Id>|
        #[trigger] n::has_quorum::<D>(c.vals, s.votes, k, c.height, r, a) && #[trigger] n::has_quorum::<D>(c.vals, s.votes, k, c.height, r, b) ==> a == b
}

/// With fewer messages there was no second quorum either.
pub proof fn lemma_fair_less<D: Dom>(c: Me<D>, s0: Node<D>, s: Node<D>)
    requires no_split::<D>(c, s), more::<D>(s0, s),
    ensures no_split::<D>(c, s0),
{
    assert forall|k: t::Kind, r: int, a: Option<D::Id>, b: Option<D::Id>|
        #[trigger] n::has_quorum::<D>(c.vals, s0.votes, k, c.height, r, a) && #[trigger] n::has_quorum::<D>(c.vals, s0.votes, k, c.height, r, b) implies a == b by {
        lemma_more_quorum::<D>(c, s0, s, k, r, a);
        lemma_more_quorum::<D>(c, s0, s, k, r, b);
    }
}

// ---------------------------------------------------------------
// Nothing left undone
// ---------------------------------------------------------------

/// The inputs still to be fed to the state machine.
pub type Todo<Ctx> = ISet<Due<Ctx>>;

pub open spec fn todo_of<Ctx: Context>(q: Seq<Due<Ctx>>) -> Todo<Ctx> { ISet::new(|x: Due<Ctx>| q.contains(x)) }

/// The value can be decided: a quorum of precommits, or a certificate.
pub open spec fn decidable<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    certified::<Ctx>(vk, r, id) || reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(id))
}

/// More than one third of the voting power voted in this round, or the keeper has spoken of it.
pub open spec fn busy<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round) -> bool {
    skips::<Ctx>(vk.vals(), vk.kv(r)) || exists|o: VKOutput<ValueId<Ctx>>| #[trigger] vk.said(r, o)
}

/// A decision is waiting.
pub open spec fn w_decide<Ctx: Context>(l: Todo<Ctx>) -> bool { exists|d: Due<Ctx>| #[trigger] l.contains(d) && d.1 is ProposalAndPrecommitValue }

pub open spec fn w_skip<Ctx: Context>(l: Todo<Ctx>, r: Round) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || d.1 == RoundInput::<Ctx>::SkipRound(r))
}

pub open spec fn w_precommit_timer<Ctx: Context>(l: Todo<Ctx>, r: Round) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && d.1 is PrecommitAny))
}

pub open spec fn w_prevote_timer<Ctx: Context>(l: Todo<Ctx>, r: Round) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 is PolkaAny || d.1 is PolkaNil || d.1 is ProposalAndPolkaCurrent)))
}

pub open spec fn w_nil<Ctx: Context>(l: Todo<Ctx>, r: Round) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 is PolkaNil || d.1 is ProposalAndPolkaCurrent)))
}

pub open spec fn w_valid<Ctx: Context>(l: Todo<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || (d.0 == r && (d.1 matches RoundInput::ProposalAndPolkaCurrent(q) && pid::<Ctx>(q) == id)))
}

/// The input makes a process at the propose step of `rs` prevote.
pub open spec fn prevotes<Ctx: Context>(rs: RoundState<Ctx>, d: Due<Ctx>) -> bool {
    d.0 == rs.round && match d.1 {
        RoundInput::Proposal(q) => q.pol_round == Round::Nil,
        RoundInput::InvalidProposal => true,
        RoundInput::ProposalAndPolkaPrevious(q) => pol_ok::<Ctx>(rs, q),
        RoundInput::InvalidProposalAndPolkaPrevious(q) => pol_ok::<Ctx>(rs, q),
        _ => false,
    }
}

pub open spec fn w_prevote<Ctx: Context>(rs: RoundState<Ctx>, l: Todo<Ctx>) -> bool {
    exists|d: Due<Ctx>| #[trigger] l.contains(d) && (d.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(rs, d))
}

/// The valid value is of this round and has this id.
pub open spec fn valid_is<Ctx: Context>(rs: RoundState<Ctx>, id: ValueId<Ctx>) -> bool {
    rs.valid matches Some(v) && v.round == rs.round && v.value.spec_id() == id
}

/// The first proposal stored for the value in the round came with the verdict valid.
pub open spec fn valid_first<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    first_for::<Ctx>(pk, r, id) matches Some(x) && x.1 == Validity::Valid
}

/// The first proposal stored for the value in the round names a polka of this same round. A polka of the round for the value is then
/// taken for the one that the proposal names, which only counts at the propose step. Upstream's host drops such a proposal
/// (handle/proposal.rs:113).
pub open spec fn stray<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round, id: ValueId<Ctx>) -> bool {
    first_for::<Ctx>(pk, r, id) matches Some(x) && x.0.message.pol_round == r
}

/// Two thirds of the round's prevotes are for such a value.
pub open spec fn astray<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, r: Round) -> bool {
    exists|id: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, r, id) && reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(id))
}

/// The proposal asks for a prevote: it is for a fresh value (L22), or it is the first for its value and the polka it
/// names is there (L28).
pub open spec fn votable<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, x: (SignedProposal<Ctx>, Validity)) -> bool {
    let p = x.0.message;
    p.pol_round == Round::Nil || (has_previous::<Ctx>(vk, rs, p) && first_for::<Ctx>(pk, rs.round, pid::<Ctx>(p)) == Some(x))
}

// Rules that apply and have not been followed. L49 is `valid_first` and `decidable`, L55 is `busy`.

/// L47: two thirds of any precommits, and no timer
pub open spec fn lacks_precommit_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>) -> bool {
    rs.step != Step::Unstarted && reached_any::<Ctx>(vk, rs.round, VoteType::Precommit) && !rs.scheduled_timeouts.has(TimeoutKind::Precommit)
}

/// L34: two thirds of any prevotes, and no timer
pub open spec fn lacks_prevote_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>) -> bool {
    rs.step == Step::Prevote && reached_any::<Ctx>(vk, rs.round, VoteType::Prevote) && !rs.scheduled_timeouts.has(TimeoutKind::Prevote)
}

/// L44: a polka for nil
pub open spec fn lacks_nil<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>) -> bool {
    rs.step == Step::Prevote && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Nil)
}

/// L36: a polka for a valid value that is not stray, nor yet the valid value of this round
pub open spec fn lacks_valid<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, id: ValueId<Ctx>) -> bool {
    &&& rs.step == Step::Prevote || (rs.step == Step::Precommit && !valid_is::<Ctx>(rs, id))
    &&& valid_first::<Ctx>(pk, rs.round, id) && !stray::<Ctx>(pk, rs.round, id) && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(id))
}

/// L22, L28: a proposal that can be voted on
pub open spec fn lacks_prevote<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, x: (SignedProposal<Ctx>, Validity)) -> bool {
    rs.step == Step::Propose && pk.props(rs.round).contains(x) && votable::<Ctx>(vk, pk, rs, x)
}

/// What a driver held, and where it stood, before the call.
pub ghost struct Past<Ctx: Context> { pub vk: VoteKeeper<Ctx>, pub pk: ProposalKeeper<Ctx>, pub rs: RoundState<Ctx> }

impl<Ctx: Context> Past<Ctx> {
    /// The process is still at the step of the round it was at.
    pub open spec fn still(self, rs: RoundState<Ctx>) -> bool { self.rs.round == rs.round && self.rs.step == rs.step }

    /// The process is in a round that was started before the call.
    pub open spec fn in_round(self, rs: RoundState<Ctx>) -> bool { self.rs.round == rs.round && self.rs.step != Step::Unstarted }
}

// Each rule that applies has its input in `l`, or applied before the call too, with `z` what was there then. Without `z`, each has its input in `l`.

/// L49. For a value of the present round, that round was started before the call too: one that starts with a decision at hand is decided. A value
/// of another round is left undone if it was undone before.
pub open spec fn done_decide<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    forall|r: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id)
        ==> w_decide::<Ctx>(l) || (z matches Some(p) && valid_first::<Ctx>(p.pk, r, id) && decidable::<Ctx>(p.vk, r, id) && (r == rs.round && rs.step != Step::Unstarted ==> p.in_round(rs)))
}

/// L55. This rule is about later rounds, and asks for no step of the present one.
pub open spec fn done_skip<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    forall|r: Round| rv(r) > rv(rs.round) && #[trigger] busy::<Ctx>(vk, r) ==> w_skip::<Ctx>(l, r) || (z matches Some(p) && busy::<Ctx>(p.vk, r))
}

/// L47
pub open spec fn done_precommit_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    lacks_precommit_timer::<Ctx>(vk, rs) ==> w_precommit_timer::<Ctx>(l, rs.round) || (z matches Some(p) && p.still(rs) && lacks_precommit_timer::<Ctx>(p.vk, p.rs))
}

/// L34, but for a polka for a stray value, which starts no timer when it comes. A step that begins with it finds it.
pub open spec fn done_prevote_timer<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    lacks_prevote_timer::<Ctx>(vk, rs) ==> w_prevote_timer::<Ctx>(l, rs.round) || match z {
        Some(p) => p.still(rs) && (astray::<Ctx>(vk, pk, rs.round) || (lacks_prevote_timer::<Ctx>(p.vk, p.rs) && !astray::<Ctx>(p.vk, p.pk, rs.round))),
        None => astray::<Ctx>(vk, pk, rs.round),
    }
}

/// L44
pub open spec fn done_nil<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    lacks_nil::<Ctx>(vk, rs) ==> w_nil::<Ctx>(l, rs.round) || (z matches Some(p) && p.still(rs) && lacks_nil::<Ctx>(p.vk, p.rs))
}

/// L36
pub open spec fn done_valid<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs, id)
        ==> w_valid::<Ctx>(l, rs.round, id) || (z matches Some(p) && p.rs.round == rs.round && lacks_valid::<Ctx>(p.vk, p.pk, p.rs, id))
}

/// L22, L28
pub open spec fn done_prevote<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs, x)
        ==> w_prevote::<Ctx>(rs, l) || (z matches Some(p) && p.still(rs) && lacks_prevote::<Ctx>(p.vk, p.pk, p.rs, x))
}

/// Every rule that the stored votes and proposals allow is followed, or its input is in `l`, or it was left undone before the call.
#[verifier::opaque]
pub open spec fn settled_but<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>) -> bool {
    rs.step != Step::Commit ==> {
        &&& done_decide::<Ctx>(vk, pk, rs, l, z)
        &&& done_skip::<Ctx>(vk, rs, l, z)
        &&& done_precommit_timer::<Ctx>(vk, rs, l, z)
        &&& done_prevote_timer::<Ctx>(vk, pk, rs, l, z)
        &&& done_nil::<Ctx>(vk, rs, l, z)
        &&& done_valid::<Ctx>(vk, pk, rs, l, z)
        &&& done_prevote::<Ctx>(vk, pk, rs, l, z)
    }
}

/// Before anything of the call is taken in, whatever is undone was undone.
pub proof fn lemma_as_before<Ctx: Context>(p: Past<Ctx>)
    ensures settled_but::<Ctx>(p.vk, p.pk, p.rs, ISet::empty(), Some(p)),
{
    reveal(settled_but);
}

/// A round is named, and has not begun: of what applies, only a decision and a later round do not wait for its beginning.
pub proof fn lemma_told<Ctx: Context>(p: Past<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>)
    requires rs.step == Step::Unstarted,
    ensures settled_but::<Ctx>(p.vk, p.pk, rs, l, Some(p)),
{
    reveal(settled_but);
}

/// If nothing was left undone before the call, nothing is after it.
pub proof fn lemma_clean<Ctx: Context>(p: Past<Ctx>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>)
    requires
        settled_but::<Ctx>(p.vk, p.pk, p.rs, ISet::empty(), None), settled_but::<Ctx>(vk, pk, rs, ISet::empty(), Some(p)),
        rv(p.rs.round) <= rv(rs.round), p.rs.step == Step::Commit ==> rs.step == Step::Commit,
    ensures settled_but::<Ctx>(vk, pk, rs, ISet::empty(), None),
{
    reveal(settled_but);
    let l = ISet::<Due<Ctx>>::empty();
    if rs.step != Step::Commit {
        assert forall|r: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id) implies w_decide::<Ctx>(l) by {
            if !w_decide::<Ctx>(l) { assert(valid_first::<Ctx>(p.pk, r, id) && decidable::<Ctx>(p.vk, r, id)); }
        }
        assert forall|r: Round| rv(r) > rv(rs.round) && #[trigger] busy::<Ctx>(vk, r) implies w_skip::<Ctx>(l, r) by {
            if !w_skip::<Ctx>(l, r) { assert(busy::<Ctx>(p.vk, r)); }
        }
        assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs, id) implies w_valid::<Ctx>(l, rs.round, id) by {
            if !w_valid::<Ctx>(l, rs.round, id) { assert(lacks_valid::<Ctx>(p.vk, p.pk, p.rs, id)); }
        }
        assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs, x) implies w_prevote::<Ctx>(rs, l) by {
            if !w_prevote::<Ctx>(rs, l) { assert(lacks_prevote::<Ctx>(p.vk, p.pk, p.rs, x)); }
        }
    }
}

/// Whatever the keeper said still holds.
pub open spec fn spoken<Ctx: Context>(vk: VoteKeeper<Ctx>) -> bool {
    forall|r: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk.said(r, o) ==> holds::<Ctx>(vk, r, o)
}

pub open spec fn holds<Ctx: Context>(vk: VoteKeeper<Ctx>, r: Round, o: VKOutput<ValueId<Ctx>>) -> bool {
    match o {
        VKOutput::PolkaAny => reached_any::<Ctx>(vk, r, VoteType::Prevote),
        VKOutput::PolkaNil => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil),
        VKOutput::PolkaValue(v) => reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Val(v)),
        VKOutput::PrecommitAny => reached_any::<Ctx>(vk, r, VoteType::Precommit),
        VKOutput::PrecommitValue(v) => reached::<Ctx>(vk, r, VoteType::Precommit, NilOrVal::Val(v)),
        VKOutput::SkipRound(q) => q == r && skips::<Ctx>(vk.vals(), vk.kv(r)),
    }
}

// ---------------------------------------------------------------
// After a step change, everything the new step allows is found
// ---------------------------------------------------------------

/// The keepers and the log agree, at this round.
pub open spec fn in_step<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>) -> bool {
    &&& same::<Ctx>(rs, s) && votes_in::<Ctx>(c, vk, s) && props_in::<Ctx>(c, pk, s)
    &&& rs.height == c.height && rs.round != Round::Nil && rv(rs.round) == s.round
}

/// The first proposal stored for an id is a stored one, for this id and round.
pub proof fn lemma_first<Ctx: Context>(c: Me<Sh<Ctx>>, pk: ProposalKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round, id: ValueId<Ctx>)
    requires props_in::<Ctx>(c, pk, s),
    ensures first_for::<Ctx>(pk, r, id) matches Some(y) ==> {
        &&& 0 <= place_id::<Ctx>(pk.props(r), id) < pk.props(r).len() && pk.props(r)[place_id::<Ctx>(pk.props(r), id)] == y
        &&& pid::<Ctx>(y.0.message) == id && y.0.message.round == r && y.0.message.height == c.height && prop_in::<Ctx>(c, s, y.0.message, y.1 == Validity::Valid)
    },
{
    lemma_place_id::<Ctx>(pk.props(r), id);
    let j = place_id::<Ctx>(pk.props(r), id);
    if j >= 0 { let y = pk.props(r)[j]; assert(prop_in::<Ctx>(c, s, y.0.message, y.1 == Validity::Valid)); }
}

/// After a change to the propose, prevote or precommit step, `mux_step` finds all that the step allows.
proof fn lemma_step_found<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, l: Todo<Ctx>)
    requires
        votes_in::<Ctx>(c, vk, s), props_in::<Ctx>(c, pk, s),
        rs.round != Round::Nil,
        forall|x: Due<Ctx>| #[trigger] mux_step::<Ctx>(vk, pk, rs, rs.round).contains(x) ==> l.contains(x),
    ensures
        lacks_precommit_timer::<Ctx>(vk, rs) ==> w_precommit_timer::<Ctx>(l, rs.round),
        lacks_prevote_timer::<Ctx>(vk, rs) ==> w_prevote_timer::<Ctx>(l, rs.round),
        lacks_nil::<Ctx>(vk, rs) ==> w_nil::<Ctx>(l, rs.round),
        forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs, x) ==> w_prevote::<Ctx>(rs, l),
        rs.step == Step::Prevote ==> forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs, id) ==> w_valid::<Ctx>(l, rs.round, id),
{
    let r = rs.round;
    let ps = pk.props(r);
    let a = mux_all::<Ctx>(vk, pk, rs, r, ps);
    let b = non_value::<Ctx>(vk, r);
    let m = mux_step::<Ctx>(vk, pk, rs, r);
    lemma_mux_all::<Ctx>(vk, pk, rs, r, ps);
    assert forall|x: Due<Ctx>| a.contains(x) implies #[trigger] m.contains(x) by {
        let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
        assert(m[j] == x);
    }
    assert forall|j: int| 0 <= j < b.len() implies l.contains(mux_threshold::<Ctx>(pk, rs, #[trigger] b[j], r)) by {
        assert(m[a.len() + j] == mux_threshold::<Ctx>(pk, rs, b[j], r));
        assert(m.contains(m[a.len() + j]));
    }
    if reached_any::<Ctx>(vk, r, VoteType::Precommit) {
        assert(b[b.len() - 1] == VKOutput::<ValueId<Ctx>>::PrecommitAny);
        assert(l.contains((r, RoundInput::<Ctx>::PrecommitAny)));
    }
    if reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil) {
        assert(b[0] == VKOutput::<ValueId<Ctx>>::PolkaNil);
        assert(l.contains((r, RoundInput::<Ctx>::PolkaNil)));
    } else if reached_any::<Ctx>(vk, r, VoteType::Prevote) {
        assert(b[0] == VKOutput::<ValueId<Ctx>>::PolkaAny);
        assert(l.contains((r, RoundInput::<Ctx>::PolkaAny)));
    }
    assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs, x) implies w_prevote::<Ctx>(rs, l) by {
        let i = choose|i: int| 0 <= i < pk.props(rs.round).len() && pk.props(rs.round)[i] == x;
        assert(x.0.message.round == r);
        let d = mux_each::<Ctx>(vk, pk, rs, r, ps[i]);
        assert(d is Some);
        assert(a.contains(d->Some_0));
        assert(m.contains(d->Some_0));
        assert(l.contains(d->Some_0));
    }
    if rs.step == Step::Prevote {
        assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs, id) implies w_valid::<Ctx>(l, rs.round, id) by {
            lemma_first::<Ctx>(c, pk, s, r, id);
            let i = place_id::<Ctx>(ps, id);
            let d = mux_each::<Ctx>(vk, pk, rs, r, ps[i]);
            assert(d is Some);
            assert(a.contains(d->Some_0));
            assert(m.contains(d->Some_0));
            assert(l.contains(d->Some_0));
        }
    }
}

/// When a round starts, a value of it that can be decided is found (L49).
proof fn lemma_start_decides<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, l: Todo<Ctx>, id: ValueId<Ctx>)
    requires
        props_in::<Ctx>(c, pk, s), rs.round != Round::Nil, rs.step == Step::Propose, rs.decision is None,
        forall|x: Due<Ctx>| #[trigger] mux_step::<Ctx>(vk, pk, rs, rs.round).contains(x) ==> l.contains(x),
        valid_first::<Ctx>(pk, rs.round, id), decidable::<Ctx>(vk, rs.round, id),
    ensures w_decide::<Ctx>(l),
{
    let r = rs.round;
    let ps = pk.props(r);
    let a = mux_all::<Ctx>(vk, pk, rs, r, ps);
    let m = mux_step::<Ctx>(vk, pk, rs, r);
    lemma_mux_all::<Ctx>(vk, pk, rs, r, ps);
    lemma_first::<Ctx>(c, pk, s, r, id);
    let d = mux_each::<Ctx>(vk, pk, rs, r, ps[place_id::<Ctx>(ps, id)]);
    assert(d is Some && d->Some_0.1 is ProposalAndPrecommitValue);
    assert(a.contains(d->Some_0));
    let j = choose|j: int| 0 <= j < a.len() && a[j] == d->Some_0;
    assert(m[j] == d->Some_0);
    assert(m.contains(d->Some_0));
    assert(l.contains(d->Some_0));
}

/// Two reached values of one round are one.
proof fn lemma_one_value<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>, q: Option<ValueId<Ctx>>)
    requires votes_in::<Ctx>(c, vk, s), no_split::<Sh<Ctx>>(c, s), reached::<Ctx>(vk, r, k, id), n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r), q),
    ensures idv(id) == q,
{
    lemma_reached::<Ctx>(c, vk, s, r, k, id);
}

/// Feeding one input to the state machine settles what the input was for, and finds what the new step allows.
///
/// `rest` is what is still to be fed after `d`; `pend` is what an earlier step change of the same call found.
pub proof fn lemma_fed<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>,
    proposer: Ctx::Address, d: Due<Ctx>, rs2: RoundState<Ctx>, rest: Todo<Ctx>, pend: Todo<Ctx>, l: Todo<Ctx>, l2: Todo<Ctx>, z: Option<Past<Ctx>>)
    requires
        in_step::<Ctx>(c, vk, pk, rs, s), no_split::<Sh<Ctx>>(c, s), entitled::<Ctx>(c, s, d),
        d.1 is NewRound ==> d.0 == rs.round,
        ({
            let nx = next_of::<Ctx>(rs, c.addr, proposer, d.0, d.1);
            &&& rs2 == (RoundState::<Ctx> { scheduled_timeouts: rs2.scheduled_timeouts, ..nx.s })
            &&& timers_v(rs2.scheduled_timeouts) == nx.timers
        }),
        settled_but::<Ctx>(vk, pk, rs, l, z),
        forall|x: Due<Ctx>| #[trigger] l.contains(x) ==> x == d || rest.contains(x) || pend.contains(x),
        // no decision and no round change waits in `pend`, and a call begins with nothing there
        forall|x: Due<Ctx>| #[trigger] pend.contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
        d.1 is TimeoutPrevote ==> forall|x: Due<Ctx>| !#[trigger] pend.contains(x),
        forall|x: Due<Ctx>| #[trigger] rest.contains(x) ==> l2.contains(x),
        if rs2.step != rs.step && rs2.step != Step::Unstarted { forall|x: Due<Ctx>| #[trigger] mux_step::<Ctx>(vk, pk, rs2, d.0).contains(x) ==> l2.contains(x) }
        else { forall|x: Due<Ctx>| #[trigger] pend.contains(x) ==> l2.contains(x) },
    ensures
        settled_but::<Ctx>(vk, pk, rs2, l2, z),
{
    reveal(settled_but);
    let nx = next_of::<Ctx>(rs, c.addr, proposer, d.0, d.1);
    if rs.step != Step::Commit && rs2.step != Step::Commit {
        assert(!(d.1 is ProposalAndPrecommitValue));
        lemma_timers::<Ctx>(rs, rs2);
        let kept = |x: Due<Ctx>| x != d && l.contains(x);
        // L49 and L55: what waits for them is not in `pend`
        assert(done_decide::<Ctx>(vk, pk, rs2, l2, z)) by {
            assert forall|r: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, r, id) && decidable::<Ctx>(vk, r, id) && !w_decide::<Ctx>(l2)
                implies (z matches Some(p) && valid_first::<Ctx>(p.pk, r, id) && decidable::<Ctx>(p.vk, r, id) && (r == rs2.round && rs2.step != Step::Unstarted ==> p.in_round(rs2))) by {
                if w_decide::<Ctx>(l) {
                    let x = choose|x: Due<Ctx>| #[trigger] l.contains(x) && x.1 is ProposalAndPrecommitValue;
                    assert(rest.contains(x));
                    assert(l2.contains(x));
                }
                if r == rs2.round && rs2.step != Step::Unstarted {
                    // the round starts with this input, or it was started and is the same
                    if rs.step == Step::Unstarted { assert(d.0 == rs2.round && rs2.step == Step::Propose); lemma_start_decides::<Ctx>(c, vk, pk, rs2, s, l2, id); }
                    assert(rs2.round == rs.round);
                }
            }
        }
        assert(done_skip::<Ctx>(vk, rs2, l2, z)) by {
            assert(rv(rs2.round) >= rv(rs.round));
            assert forall|r: Round| rv(r) > rv(rs2.round) && #[trigger] busy::<Ctx>(vk, r) && w_skip::<Ctx>(l, r) implies w_skip::<Ctx>(l2, r) by {
                let x = choose|x: Due<Ctx>| #[trigger] l.contains(x) && (x.1 is ProposalAndPrecommitValue || x.1 == RoundInput::<Ctx>::SkipRound(r));
                assert(x != d);
                assert(rest.contains(x));
                assert(l2.contains(x));
            }
        }
        if rs2.step != rs.step && rs2.step != Step::Unstarted {
            assert(d.0 == rs2.round);
            lemma_step_found::<Ctx>(c, vk, pk, rs2, s, l2);
            assert(done_valid::<Ctx>(vk, pk, rs2, l2, z)) by {
                assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs2, id) && !w_valid::<Ctx>(l2, rs2.round, id)
                    implies (z matches Some(p) && p.rs.round == rs2.round && lacks_valid::<Ctx>(p.vk, p.pk, p.rs, id)) by {
                    assert(rs2.step == Step::Precommit && rs.step == Step::Prevote && rs2.round == rs.round);
                    assert(lacks_valid::<Ctx>(vk, pk, rs, id));
                    match d.1 {
                        RoundInput::ProposalAndPolkaCurrent(q) => { lemma_one_value::<Ctx>(c, vk, s, rs.round, VoteType::Prevote, NilOrVal::Val(id), Some(pid::<Ctx>(q))); },
                        RoundInput::PolkaNil => { lemma_one_value::<Ctx>(c, vk, s, rs.round, VoteType::Prevote, NilOrVal::Val(id), None); },
                        _ => {
                            if w_valid::<Ctx>(l, rs.round, id) {
                                let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || (y.0 == rs.round && (y.1 matches RoundInput::ProposalAndPolkaCurrent(q) && pid::<Ctx>(q) == id)));
                                assert(l2.contains(y));
                            }
                        },
                    }
                }
            }
        } else if rs2.step != Step::Unstarted {
            // the step is the same, and so is the round
            assert(rs2.step == rs.step && rs2.round == rs.round);
            assert forall|x: Due<Ctx>| x != d && #[trigger] l.contains(x) implies l2.contains(x) by {}
            assert(done_precommit_timer::<Ctx>(vk, rs2, l2, z)) by {
                if lacks_precommit_timer::<Ctx>(vk, rs2) && w_precommit_timer::<Ctx>(l, rs.round) {
                    let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || (y.0 == rs.round && y.1 is PrecommitAny));
                    assert(y != d);
                    assert(l2.contains(y));
                }
            }
            assert(done_prevote_timer::<Ctx>(vk, pk, rs2, l2, z)) by {
                if lacks_prevote_timer::<Ctx>(vk, rs2) && w_prevote_timer::<Ctx>(l, rs.round) {
                    let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || (y.0 == rs.round && (y.1 is PolkaAny || y.1 is PolkaNil || y.1 is ProposalAndPolkaCurrent)));
                    assert(y != d);
                    assert(l2.contains(y));
                }
            }
            assert(done_nil::<Ctx>(vk, rs2, l2, z)) by {
                if lacks_nil::<Ctx>(vk, rs) && w_nil::<Ctx>(l, rs.round) {
                    let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || (y.0 == rs.round && (y.1 is PolkaNil || y.1 is ProposalAndPolkaCurrent)));
                    assert(y != d);
                    assert(l2.contains(y));
                }
            }
            assert(done_prevote::<Ctx>(vk, pk, rs2, l2, z)) by {
                assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk, rs2, x) && !w_prevote::<Ctx>(rs2, l2)
                    implies (z matches Some(p) && p.still(rs2) && lacks_prevote::<Ctx>(p.vk, p.pk, p.rs, x)) by {
                    assert(lacks_prevote::<Ctx>(vk, pk, rs, x));
                    if w_prevote::<Ctx>(rs, l) {
                        let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(rs, y));
                        assert(y != d);
                        assert(l2.contains(y));
                        assert(y.1 is ProposalAndPrecommitValue || prevotes::<Ctx>(rs2, y));
                    }
                }
            }
            assert(done_valid::<Ctx>(vk, pk, rs2, l2, z)) by {
                assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk, rs2, id) && !w_valid::<Ctx>(l2, rs2.round, id)
                    implies (z matches Some(p) && p.rs.round == rs2.round && lacks_valid::<Ctx>(p.vk, p.pk, p.rs, id)) by {
                    if d.0 == rs.round && d.1 is ProposalAndPolkaCurrent {
                        lemma_one_value::<Ctx>(c, vk, s, rs.round, VoteType::Prevote, NilOrVal::Val(id), Some(pid::<Ctx>(d.1->ProposalAndPolkaCurrent_0)));
                    } else {
                        assert(lacks_valid::<Ctx>(vk, pk, rs, id));
                        if w_valid::<Ctx>(l, rs.round, id) {
                            let y = choose|y: Due<Ctx>| #[trigger] l.contains(y) && (y.1 is ProposalAndPrecommitValue || (y.0 == rs.round && (y.1 matches RoundInput::ProposalAndPolkaCurrent(q) && pid::<Ctx>(q) == id)));
                            assert(y != d);
                            assert(l2.contains(y));
                        }
                    }
                }
            }
        }
    }
}

/// Timers are read back from the bits.
proof fn lemma_timers<Ctx: Context>(rs: RoundState<Ctx>, rs2: RoundState<Ctx>)
    ensures
        rs.scheduled_timeouts.has(TimeoutKind::Prevote) == timers_v(rs.scheduled_timeouts).contains(t::Clock::Prevote),
        rs.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs.scheduled_timeouts).contains(t::Clock::Precommit),
        rs2.scheduled_timeouts.has(TimeoutKind::Prevote) == timers_v(rs2.scheduled_timeouts).contains(t::Clock::Prevote),
        rs2.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs2.scheduled_timeouts).contains(t::Clock::Precommit),
{
}

} // verus!
