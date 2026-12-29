//! What a vote, a certificate or a proposal newly allows is what the multiplexer picks when it arrives.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds, skips, says_of, vote_applied, threshold_of, output_of};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, lemma_power_mono, lemma_power_ext};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node};

verus! {

// ---------------------------------------------------------------
// The keepers hold what the log has
// ---------------------------------------------------------------

pub proof fn lemma_votes_more<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, s0: Node<Sh<Ctx>>, s: Node<Sh<Ctx>>)
    requires votes_in::<Ctx>(c, vk, s0), more::<Sh<Ctx>>(s0, s),
    ensures votes_in::<Ctx>(c, vk, s),
{
    assert forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) is Some implies ({
        let x = vk.commit_certificates.spec_get(r)->Some_0;
        &&& x.height == c.height && r != Round::Nil
        &&& n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Precommit, c.height, rv(r), Some(x.value_id))
    }) by {
        let x = vk.commit_certificates.spec_get(r)->Some_0;
        lemma_more_quorum::<Sh<Ctx>>(c, s0, s, t::Kind::Precommit, rv(r), Some(x.value_id));
    }
}

pub proof fn lemma_props_more<Ctx: Context>(c: Me<Sh<Ctx>>, pk: ProposalKeeper<Ctx>, s0: Node<Sh<Ctx>>, s: Node<Sh<Ctx>>)
    requires props_in::<Ctx>(c, pk, s0), more::<Sh<Ctx>>(s0, s),
    ensures props_in::<Ctx>(c, pk, s),
{
    assert forall|r: Round, i: int| 0 <= i < pk.props(r).len() implies {
        let x = #[trigger] pk.props(r)[i];
        x.0.message.round == r && prop_in::<Ctx>(c, s, x.0.message, x.1 == Validity::Valid)
    } by {
        let x = pk.props(r)[i];
        assert(prop_in::<Ctx>(c, s0, x.0.message, x.1 == Validity::Valid));
    }
}

/// Storing a received vote.
pub proof fn lemma_votes_in_vote<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, v: SignedVote<Ctx>, now: Round, over: bool, out: Option<VKOutput<ValueId<Ctx>>>)
    requires
        votes_in::<Ctx>(c, vk, s), vote_applied::<Ctx>(vk, vk1, v, now, over, out),
        s.votes.contains(vote_v::<Ctx>(v.message)), v.message.height == c.height, v.message.round != Round::Nil,
    ensures votes_in::<Ctx>(c, vk1, s),
{
    let r0 = v.message.round;
    vk.lemma_kv(r0);
    lemma_added::<Ctx>(vk.kv(r0), v, over);
    assert forall|r: Round, i: int| 0 <= i < vk1.kv(r).len() implies {
        let w = (#[trigger] vk1.kv(r)[i]).message;
        w.height == c.height && s.votes.contains(vote_v::<Ctx>(w))
    } by {
        let w = vk1.kv(r)[i];
        if r == r0 {
            if w != v {
                assert(vk.kv(r0).contains(w));
                let j = choose|j: int| 0 <= j < vk.kv(r0).len() && vk.kv(r0)[j] == w;
                assert(vk.kv(r0)[j].message.height == c.height);
            }
        } else {
            assert(vk1.kv(r) == vk.kv(r));
            assert(vk.kv(r)[i].message.height == c.height);
        }
    }
    assert(vk1.kv(Round::Nil) == vk.kv(Round::Nil));
}

/// Storing a received proposal.
pub proof fn lemma_props_in_prop<Ctx: Context>(c: Me<Sh<Ctx>>, pk: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, s: Node<Sh<Ctx>>, p: SignedProposal<Ctx>, ok: Validity)
    requires
        props_in::<Ctx>(c, pk, s), pk1.wf(), prop_in::<Ctx>(c, s, p.message, ok == Validity::Valid), p.message.round != Round::Nil,
        pk1.props(p.message.round) == stored::<Ctx>(pk.props(p.message.round), p, ok),
        forall|q: Round| q != p.message.round ==> #[trigger] pk1.props(q) == pk.props(q),
    ensures props_in::<Ctx>(c, pk1, s),
{
    let r0 = p.message.round;
    lemma_place::<Ctx>(pk.props(r0), p.message);
    assert(pk1.props(Round::Nil) == pk.props(Round::Nil));
    assert forall|r: Round, i: int| 0 <= i < pk1.props(r).len() implies {
        let x = #[trigger] pk1.props(r)[i];
        x.0.message.round == r && prop_in::<Ctx>(c, s, x.0.message, x.1 == Validity::Valid)
    } by {
        let x = pk1.props(r)[i];
        if r != r0 { assert(pk1.props(r) == pk.props(r)); }
        if i < pk.props(r).len() { let y = pk.props(r)[i]; assert(prop_in::<Ctx>(c, s, y.0.message, y.1 == Validity::Valid)); }
    }
}

// ---------------------------------------------------------------
// What votes of one type, round and value change
// ---------------------------------------------------------------

/// `vk1` is `vk0` after votes `(k, r, id)`; `over`: they came with a certificate.
pub open spec fn grown<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>, over: bool) -> bool {
    &&& vk1.vals() == vk0.vals()
    &&& forall|q: Round| q != r ==> #[trigger] vk1.kv(q) == vk0.kv(q)
    &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| q != r ==> #[trigger] vk1.said(q, o) == vk0.said(q, o)
    &&& forall|j: VoteType, x: NilOrVal<ValueId<Ctx>>| !(j == k && x == id) ==> (#[trigger] reached::<Ctx>(vk1, r, j, x) ==> reached::<Ctx>(vk0, r, j, x))
    &&& forall|j: VoteType, x: NilOrVal<ValueId<Ctx>>| !over || j != k || x == id ==> (#[trigger] reached::<Ctx>(vk0, r, j, x) ==> reached::<Ctx>(vk1, r, j, x))
    &&& forall|j: VoteType| j != k ==> (#[trigger] reached_any::<Ctx>(vk1, r, j) ==> reached_any::<Ctx>(vk0, r, j))
    &&& forall|j: VoteType| #[trigger] reached_any::<Ctx>(vk0, r, j) ==> reached_any::<Ctx>(vk1, r, j)
    &&& skips::<Ctx>(vk0.vals(), vk0.kv(r)) ==> skips::<Ctx>(vk1.vals(), vk1.kv(r))
    // what the keeper newly said is of these votes
    &&& forall|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o) ==> vk0.said(r, o) || (holds::<Ctx>(vk1, r, o) && about::<Ctx>(k, id, o))
    &&& forall|o: VKOutput<ValueId<Ctx>>| #[trigger] vk0.said(r, o) ==> vk1.said(r, o)
}

pub open spec fn about<Ctx: Context>(k: VoteType, id: NilOrVal<ValueId<Ctx>>, o: VKOutput<ValueId<Ctx>>) -> bool {
    match o {
        VKOutput::PolkaNil => k == VoteType::Prevote && id == NilOrVal::<ValueId<Ctx>>::Nil,
        VKOutput::PolkaValue(v) => k == VoteType::Prevote && id == NilOrVal::Val(v),
        VKOutput::PrecommitValue(v) => k == VoteType::Precommit && id == NilOrVal::Val(v),
        _ => true,
    }
}

pub proof fn lemma_grown_self<Ctx: Context>(vk: VoteKeeper<Ctx>, k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>, over: bool)
    ensures grown::<Ctx>(vk, vk, k, r, id, over),
{
}

pub proof fn lemma_grown_trans<Ctx: Context>(a: VoteKeeper<Ctx>, b: VoteKeeper<Ctx>, d: VoteKeeper<Ctx>, k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>)
    requires grown::<Ctx>(a, b, k, r, id, true), grown::<Ctx>(b, d, k, r, id, true),
    ensures grown::<Ctx>(a, d, k, r, id, true),
{
    assert forall|o: VKOutput<ValueId<Ctx>>| #[trigger] d.said(r, o) implies a.said(r, o) || (holds::<Ctx>(d, r, o) && about::<Ctx>(k, id, o)) by {
        if b.said(r, o) && !a.said(r, o) {
            assert(holds::<Ctx>(b, r, o) && about::<Ctx>(k, id, o));
        }
    }
    assert forall|j: VoteType, x: NilOrVal<ValueId<Ctx>>| !(j == k && x == id) implies (#[trigger] reached::<Ctx>(d, r, j, x) ==> reached::<Ctx>(a, r, j, x)) by {
        if reached::<Ctx>(d, r, j, x) { assert(reached::<Ctx>(b, r, j, x)); }
    }
    assert forall|j: VoteType| j != k implies (#[trigger] reached_any::<Ctx>(d, r, j) ==> reached_any::<Ctx>(a, r, j)) by {
        if reached_any::<Ctx>(d, r, j) { assert(reached_any::<Ctx>(b, r, j)); }
    }
}

/// One vote of a validator.
pub proof fn lemma_vote_grown<Ctx: Context>(vk: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round, over: bool, out: Option<VKOutput<ValueId<Ctx>>>)
    requires vk.wf(), vote_applied::<Ctx>(vk, vk1, v, now, over, out),
    ensures grown::<Ctx>(vk, vk1, v.message.typ, v.message.round, v.message.value, over),
{
    let r = v.message.round;
    let k = v.message.typ;
    let id = v.message.value;
    let a0 = v.message.validator_address;
    let kv = vk.kv(r);
    let kv1 = vk1.kv(r);
    let vals = vk.vals();
    vk.lemma_kv(r);
    if member(vals, a0) {
        lemma_added::<Ctx>(kv, v, over);
        lemma_idx::<Ctx>(kv, k, a0);
        let fresh = over || idx::<Ctx>(kv, k, a0) < 0;
        assert forall|j: VoteType, x: NilOrVal<ValueId<Ctx>>| !(j == k && x == id) implies (#[trigger] reached::<Ctx>(vk1, r, j, x) ==> reached::<Ctx>(vk, r, j, x)) by {
            assert forall|i: int| 0 <= i < vals.len() && casts::<Ctx>(kv1, j, x)((#[trigger] vals[i]).0) implies casts::<Ctx>(kv, j, x)(vals[i].0) by {
                assert(casts::<Ctx>(kv1, j, x)(vals[i].0) == (if is_vote::<Ctx>(v, j, vals[i].0) && fresh { x == id } else { casts::<Ctx>(kv, j, x)(vals[i].0) }));
            }
            lemma_power_mono(vals, casts::<Ctx>(kv1, j, x), casts::<Ctx>(kv, j, x));
        }
        assert forall|j: VoteType, x: NilOrVal<ValueId<Ctx>>| !over || j != k || x == id implies (#[trigger] reached::<Ctx>(vk, r, j, x) ==> reached::<Ctx>(vk1, r, j, x)) by {
            assert forall|i: int| 0 <= i < vals.len() && casts::<Ctx>(kv, j, x)((#[trigger] vals[i]).0) implies casts::<Ctx>(kv1, j, x)(vals[i].0) by {
                let a = vals[i].0;
                assert(casts::<Ctx>(kv1, j, x)(a) == (if is_vote::<Ctx>(v, j, a) && fresh { x == id } else { casts::<Ctx>(kv, j, x)(a) }));
                if is_vote::<Ctx>(v, j, a) && fresh && x != id {
                    let i2 = choose|i2: int| 0 <= i2 < kv.len() && #[trigger] is_vote::<Ctx>(kv[i2], j, a) && kv[i2].message.value == x;
                    assert(is_vote::<Ctx>(kv[i2], k, a0));
                    assert(false);
                }
            }
            lemma_power_mono(vals, casts::<Ctx>(kv, j, x), casts::<Ctx>(kv1, j, x));
        }
        assert forall|j: VoteType| j != k implies (#[trigger] reached_any::<Ctx>(vk1, r, j) ==> reached_any::<Ctx>(vk, r, j)) by {
            assert forall|i: int| 0 <= i < vals.len() && voted::<Ctx>(kv1, j)((#[trigger] vals[i]).0) implies voted::<Ctx>(kv, j)(vals[i].0) by {
                assert(voted::<Ctx>(kv1, j)(vals[i].0) == (voted::<Ctx>(kv, j)(vals[i].0) || (j == k && vals[i].0 == a0)));
            }
            lemma_power_mono(vals, voted::<Ctx>(kv1, j), voted::<Ctx>(kv, j));
        }
        assert forall|j: VoteType| #[trigger] reached_any::<Ctx>(vk, r, j) implies reached_any::<Ctx>(vk1, r, j) by {
            assert forall|i: int| 0 <= i < vals.len() && voted::<Ctx>(kv, j)((#[trigger] vals[i]).0) implies voted::<Ctx>(kv1, j)(vals[i].0) by {
                assert(voted::<Ctx>(kv1, j)(vals[i].0) == (voted::<Ctx>(kv, j)(vals[i].0) || (j == k && vals[i].0 == a0)));
            }
            lemma_power_mono(vals, voted::<Ctx>(kv, j), voted::<Ctx>(kv1, j));
        }
        assert forall|i: int| 0 <= i < vals.len() && seen::<Ctx>(kv)((#[trigger] vals[i]).0) implies seen::<Ctx>(kv1)(vals[i].0) by {
            assert(seen::<Ctx>(kv1)(vals[i].0) == (seen::<Ctx>(kv)(vals[i].0) || vals[i].0 == a0));
        }
        lemma_power_mono(vals, seen::<Ctx>(kv), seen::<Ctx>(kv1));
        lemma_says_holds::<Ctx>(vk1, v, now);
    }
}

/// What the keeper has to say after a vote holds.
proof fn lemma_says_holds<Ctx: Context>(vk1: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round)
    ensures says_of::<Ctx>(vk1.vals(), vk1.kv(v.message.round), v, now) matches Some(o) ==>
        holds::<Ctx>(vk1, v.message.round, o) && about::<Ctx>(v.message.typ, v.message.value, o),
{
    lemma_reached_weaker::<Ctx>(vk1, v.message.round, v.message.typ, v.message.value);
}

/// Whatever the keeper said still holds, unless the votes split.
pub proof fn lemma_spoken<Ctx: Context>(c: Me<Sh<Ctx>>, vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>, over: bool)
    requires
        votes_in::<Ctx>(c, vk0, s), no_split::<Sh<Ctx>>(c, s), spoken::<Ctx>(vk0), grown::<Ctx>(vk0, vk1, k, r, id, over),
        over ==> n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r), idv(id)),
    ensures spoken::<Ctx>(vk1),
{
    assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) implies holds::<Ctx>(vk1, q, o) by {
        if q != r {
            assert(vk0.said(q, o));
            assert(vk1.kv(q) == vk0.kv(q));
        } else if vk0.said(q, o) {
            assert(holds::<Ctx>(vk0, r, o));
            let (j, x) = match o {
                VKOutput::PolkaNil => (VoteType::Prevote, NilOrVal::<ValueId<Ctx>>::Nil),
                VKOutput::PolkaValue(x) => (VoteType::Prevote, NilOrVal::Val(x)),
                VKOutput::PrecommitValue(x) => (VoteType::Precommit, NilOrVal::Val(x)),
                _ => (k, id),
            };
            if over && j == k && x != id && !(o is PolkaAny || o is PrecommitAny || o is SkipRound) {
                lemma_reached::<Ctx>(c, vk0, s, r, k, x);
            }
        }
    }
}

// ---------------------------------------------------------------
// What the votes newly allow is in `l`
// ---------------------------------------------------------------

/// What votes `(k, r, id)` allow at `rs` and did not before is in `l`.
pub open spec fn news<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>, l: Todo<Ctx>) -> bool {
    let here = r == rs.round;
    let prevote = k == VoteType::Prevote;
    &&& forall|q: Round, x: ValueId<Ctx>| #[trigger] certified::<Ctx>(vk1, q, x) ==> certified::<Ctx>(vk0, q, x) || (q == r && !prevote && id == NilOrVal::Val(x))
    &&& !prevote ==> forall|x: ValueId<Ctx>| id == NilOrVal::Val(x) && #[trigger] decidable::<Ctx>(vk1, r, x) && valid_first::<Ctx>(pk, r, x)
            ==> decidable::<Ctx>(vk0, r, x) || w_decide::<Ctx>(l)
    &&& rv(r) > rv(rs.round) && busy::<Ctx>(vk1, r) ==> busy::<Ctx>(vk0, r) || w_skip::<Ctx>(l, r)
    &&& !prevote && here && reached_any::<Ctx>(vk1, r, k) ==> reached_any::<Ctx>(vk0, r, k) || w_precommit_timer::<Ctx>(l, r)
    &&& prevote && here && !astray::<Ctx>(vk1, pk, r) && reached_any::<Ctx>(vk1, r, k) ==> reached_any::<Ctx>(vk0, r, k) || w_prevote_timer::<Ctx>(l, r)
    &&& prevote && here && id is Nil && reached::<Ctx>(vk1, r, k, id) ==> reached::<Ctx>(vk0, r, k, id) || w_nil::<Ctx>(l, r)
    &&& prevote && reached::<Ctx>(vk1, r, k, id) ==> forall|x: ValueId<Ctx>| id == NilOrVal::Val(x) ==> match #[trigger] first_for::<Ctx>(pk, rs.round, x) {
        Some(y) => {
            &&& here && !stray::<Ctx>(pk, r, x) && y.1 == Validity::Valid ==> reached::<Ctx>(vk0, r, k, id) || w_valid::<Ctx>(l, r, x)
            &&& rv(r) < rv(rs.round) && y.0.message.pol_round == r ==> reached::<Ctx>(vk0, r, k, id) || w_prevote::<Ctx>(rs, l)
        },
        None => true,
    }
}

pub proof fn lemma_arrived<Ctx: Context>(c: Me<Sh<Ctx>>, vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>,
    k: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>, over: bool, l: Todo<Ctx>)
    requires
        votes_in::<Ctx>(c, vk0, s), props_in::<Ctx>(c, pk, s), no_split::<Sh<Ctx>>(c, s), grown::<Ctx>(vk0, vk1, k, r, id, over),
        over ==> n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r), idv(id)),
        news::<Ctx>(vk0, vk1, pk, rs, k, r, id, l),
    ensures settled_but::<Ctx>(vk1, pk, rs, l, Some(Past { vk: vk0, pk, rs })),
{
    reveal(settled_but);
    let z = Past::<Ctx> { vk: vk0, pk, rs };
    if rs.step != Step::Commit {
        // L49
        assert forall|q: Round, x: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, q, x) && decidable::<Ctx>(vk1, q, x) && !decidable::<Ctx>(vk0, q, x) implies w_decide::<Ctx>(l) by {
            if q != r { assert(vk1.kv(q) == vk0.kv(q)); }
            assert(certified::<Ctx>(vk1, q, x) ==> certified::<Ctx>(vk0, q, x) || (q == r && k != VoteType::Prevote && id == NilOrVal::Val(x)));
            if q == r && reached::<Ctx>(vk1, r, VoteType::Precommit, NilOrVal::Val(x)) && !(k == VoteType::Precommit && id == NilOrVal::Val(x)) {
                assert(reached::<Ctx>(vk0, r, VoteType::Precommit, NilOrVal::Val(x)));
            }
        }
        // L55
        assert forall|q: Round| rv(q) > rv(rs.round) && #[trigger] busy::<Ctx>(vk1, q) && !busy::<Ctx>(vk0, q) implies w_skip::<Ctx>(l, q) by {
            if q != r {
                assert(vk1.kv(q) == vk0.kv(q));
                if !skips::<Ctx>(vk1.vals(), vk1.kv(q)) {
                    let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o);
                    assert(vk0.said(q, o));
                }
                assert(busy::<Ctx>(vk0, q));
            }
        }
        assert(rs.round != r ==> vk1.kv(rs.round) == vk0.kv(rs.round));
        assert(done_precommit_timer::<Ctx>(vk1, rs, l, Some(z)));
        // a polka that was there is still there
        assert(astray::<Ctx>(vk0, pk, rs.round) ==> astray::<Ctx>(vk1, pk, rs.round)) by {
            if astray::<Ctx>(vk0, pk, rs.round) {
                let x = choose|x: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, rs.round, x) && reached::<Ctx>(vk0, rs.round, VoteType::Prevote, NilOrVal::Val(x));
                if rs.round == r && over && k == VoteType::Prevote && id != NilOrVal::Val(x) { lemma_reached::<Ctx>(c, vk0, s, r, k, NilOrVal::Val(x)); }
                assert(reached::<Ctx>(vk1, rs.round, VoteType::Prevote, NilOrVal::Val(x)));
            }
        }
        assert(done_prevote_timer::<Ctx>(vk1, pk, rs, l, Some(z)));
        assert(done_nil::<Ctx>(vk1, rs, l, Some(z)));
        assert forall|y: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk1, pk, rs, y) && !lacks_valid::<Ctx>(vk0, pk, rs, y) implies w_valid::<Ctx>(l, rs.round, y) by {
            assert(first_for::<Ctx>(pk, rs.round, y) is Some);
        }
        if rs.step == Step::Propose {
            assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk1, pk, rs, x) && !lacks_prevote::<Ctx>(vk0, pk, rs, x) implies w_prevote::<Ctx>(rs, l) by {
                let p = x.0.message;
                if p.pol_round != r { assert(vk1.kv(p.pol_round) == vk0.kv(p.pol_round)); }
            }
        }
    }
}

/// One vote from the network.
pub proof fn lemma_vote_news<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>,
    v: SignedVote<Ctx>, out: Option<VKOutput<ValueId<Ctx>>>, l: Todo<Ctx>)
    requires
        vk.wf(), props_in::<Ctx>(c, pk, s),
        vote_applied::<Ctx>(vk, vk1, v, rs.round, false, out), spoken::<Ctx>(vk), v.message.round != Round::Nil,
        out matches Some(o) ==> l.contains(mux_threshold::<Ctx>(pk, rs, o, v.message.round)),
    ensures news::<Ctx>(vk, vk1, pk, rs, v.message.typ, v.message.round, v.message.value, l),
{
    let r = v.message.round;
    let k = v.message.typ;
    let id = v.message.value;
    let kv = vk.kv(r);
    let known = member(vk.vals(), v.message.validator_address);
    lemma_vote_grown::<Ctx>(vk, vk1, v, rs.round, false, out);
    lemma_reached_weaker::<Ctx>(vk1, r, k, id);
    lemma_reached_weaker::<Ctx>(vk, r, k, id);
    assert forall|x: ValueId<Ctx>| id == NilOrVal::Val(x) implies match #[trigger] first_for::<Ctx>(pk, rs.round, x) {
        Some(y) => y.0.message.round == rs.round && pid::<Ctx>(y.0.message) == x,
        None => true,
    } by {
        lemma_first::<Ctx>(c, pk, s, rs.round, x);
    }
    if !known || conflicts::<Ctx>(kv, v) {
        assert(vk1.kv(r) == kv);
        assert(busy::<Ctx>(vk1, r) ==> busy::<Ctx>(vk, r)) by {
            if busy::<Ctx>(vk1, r) && !skips::<Ctx>(vk1.vals(), vk1.kv(r)) {
                let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o);
                assert(vk.said(r, o));
            }
        }
    } else {
        let say = says_of::<Ctx>(vk.vals(), vk1.kv(r), v, rs.round);
        if let Some(o) = say {
            if vk.said(r, o) {
                assert(holds::<Ctx>(vk, r, o));
                assert(busy::<Ctx>(vk, r));
                if o is PolkaValue { lemma_reached_weaker::<Ctx>(vk, r, VoteType::Prevote, id); }
            } else {
                assert(out == Some(o));
                let d = mux_threshold::<Ctx>(pk, rs, o, r);
                assert(l.contains(d));
                if let VKOutput::PolkaValue(x) = o { if r == rs.round && stray::<Ctx>(pk, r, x) { assert(astray::<Ctx>(vk1, pk, r)); } }
            }
        } else {
            assert(busy::<Ctx>(vk1, r) && rv(r) > rv(rs.round) ==> busy::<Ctx>(vk, r)) by {
                if busy::<Ctx>(vk1, r) && rv(r) > rv(rs.round) {
                    let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o);
                    assert(vk.said(r, o));
                }
            }
        }
    }
}

/// A commit certificate: its votes, and the certificate itself, are stored.
pub proof fn lemma_commit_news<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round, id: ValueId<Ctx>, l: Todo<Ctx>)
    requires
        forall|q: Round, x: ValueId<Ctx>| #[trigger] certified::<Ctx>(vk1, q, x) ==> certified::<Ctx>(vk0, q, x) || (q == r && id == x),
        l.contains((r, mux_commit::<Ctx>(pk, rs, r, id))),
    ensures news::<Ctx>(vk0, vk1, pk, rs, VoteType::Precommit, r, NilOrVal::Val(id), l),
{
    let d = (r, mux_commit::<Ctx>(pk, rs, r, id));
    assert(l.contains(d));
}

/// A polka certificate: its votes are stored.
pub proof fn lemma_polka_news<Ctx: Context>(c: Me<Sh<Ctx>>, vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, r: Round, id: ValueId<Ctx>, l: Todo<Ctx>)
    requires
        props_in::<Ctx>(c, pk, s), r != Round::Nil, reached::<Ctx>(vk1, r, VoteType::Prevote, NilOrVal::Val(id)),
        vk1.commit_certificates == vk0.commit_certificates,
        mux_polka::<Ctx>(pk, rs, r, id) matches Some(d) ==> l.contains(d),
    ensures news::<Ctx>(vk0, vk1, pk, rs, VoteType::Prevote, r, NilOrVal::Val(id), l),
{
    lemma_first::<Ctx>(c, pk, s, rs.round, id);
    if r == rs.round && stray::<Ctx>(pk, r, id) { assert(astray::<Ctx>(vk1, pk, r)); }
    if let Some(d) = mux_polka::<Ctx>(pk, rs, r, id) { assert(l.contains(d)); }
}

/// The first proposal for a value after `p` arrives: the one that was, or `p` itself, or the one with this message, which `p` makes valid.
proof fn lemma_first_stored<Ctx: Context>(pk: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, p: SignedProposal<Ctx>, ok: Validity, q: Round, id: ValueId<Ctx>)
    requires
        pk1.props(p.message.round) == stored::<Ctx>(pk.props(p.message.round), p, ok),
        forall|q: Round| q != p.message.round ==> #[trigger] pk1.props(q) == pk.props(q),
    ensures
        match (first_for::<Ctx>(pk, q, id), first_for::<Ctx>(pk1, q, id)) {
            (Some(x), Some(y)) => y.0 == x.0 && (y != x ==> q == p.message.round && x.0.message == p.message && y.1 == ok && pid::<Ctx>(p.message) == id),
            (None, Some(y)) => y == (p, ok) && q == p.message.round && pid::<Ctx>(p.message) == id,
            (Some(_), None) => false,
            (None, None) => true,
        },
{
    let (ps, ps1) = (pk.props(q), pk1.props(q));
    lemma_place::<Ctx>(pk.props(p.message.round), p.message);
    lemma_place_id::<Ctx>(ps, id);
    lemma_place_id::<Ctx>(ps1, id);
    let (j, j1) = (place_id::<Ctx>(ps, id), place_id::<Ctx>(ps1, id));
    assert forall|i: int| 0 <= i < ps.len() implies i < ps1.len() && (#[trigger] ps1[i]).0 == ps[i].0 by {}
    if j >= 0 {
        assert(ps1[j].0.message.value.spec_id() == id);
        assert(0 <= j1 <= j);
        assert(ps[j1].0.message.value.spec_id() == id);
        assert(j1 == j);
    } else if j1 >= 0 && j1 < ps.len() {
        assert(ps[j1].0.message.value.spec_id() == id);
    }
}

/// A proposal.
pub proof fn lemma_prop_arrived<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>,
    p: SignedProposal<Ctx>, ok: Validity, l: Todo<Ctx>)
    requires
        props_in::<Ctx>(c, pk, s), props_in::<Ctx>(c, pk1, s), prop_in::<Ctx>(c, s, p.message, ok == Validity::Valid),
        rs.round != Round::Nil, rs.decision is Some <==> rs.step == Step::Commit,
        pk1.props(p.message.round) == stored::<Ctx>(pk.props(p.message.round), p, ok),
        forall|q: Round| q != p.message.round ==> #[trigger] pk1.props(q) == pk.props(q),
        mux_prop::<Ctx>(vk, rs, p.message, ok) matches Some(x) ==> l.contains((p.message.round, x)),
    ensures settled_but::<Ctx>(vk, pk1, rs, l, Some(Past { vk, pk, rs })),
{
    reveal(settled_but);
    let r = p.message.round;
    let z = Past::<Ctx> { vk, pk, rs };
    let ps = pk.props(r);
    let ps1 = pk1.props(r);
    let m = p.message;
    lemma_place::<Ctx>(ps, m);
    // `p` is new, or makes the stored one with its message valid
    assert forall|i: int| 0 <= i < ps1.len() implies (i < ps.len() && #[trigger] ps1[i] == ps[i]) || (ps1[i].0.message == m && ps1[i].1 == ok && (i < ps.len() ==> ps[i].0 == ps1[i].0)) by {}
    if let Some(x) = mux_prop::<Ctx>(vk, rs, m, ok) { assert(l.contains((r, x))); }
    if rs.step != Step::Commit {
        assert forall|q: Round, x: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk1, q, x) && decidable::<Ctx>(vk, q, x) && !valid_first::<Ctx>(pk, q, x) implies w_decide::<Ctx>(l) by {
            lemma_first_stored::<Ctx>(pk, pk1, p, ok, q, x);
            assert(l.contains((r, RoundInput::ProposalAndPrecommitValue(m))));
        }
        assert(astray::<Ctx>(vk, pk, rs.round) ==> astray::<Ctx>(vk, pk1, rs.round)) by {
            if astray::<Ctx>(vk, pk, rs.round) {
                let x = choose|x: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, rs.round, x) && reached::<Ctx>(vk, rs.round, VoteType::Prevote, NilOrVal::Val(x));
                lemma_first_stored::<Ctx>(pk, pk1, p, ok, rs.round, x);
                assert(stray::<Ctx>(pk1, rs.round, x));
            }
        }
        assert(done_prevote_timer::<Ctx>(vk, pk1, rs, l, Some(z)));
        if rs.round != r { assert(pk1.props(rs.round) == pk.props(rs.round)); }
        assert forall|y: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk, pk1, rs, y) && !lacks_valid::<Ctx>(vk, pk, rs, y) implies w_valid::<Ctx>(l, rs.round, y) by {
            lemma_first_stored::<Ctx>(pk, pk1, p, ok, rs.round, y);
            assert(!valid_first::<Ctx>(pk, rs.round, y));
            assert(mux_prop::<Ctx>(vk, rs, m, ok) is Some);
        }
        if rs.step == Step::Propose {
            assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk, pk1, rs, x) && !lacks_prevote::<Ctx>(vk, pk, rs, x) implies w_prevote::<Ctx>(rs, l) by {
                let i = choose|i: int| 0 <= i < pk1.props(rs.round).len() && pk1.props(rs.round)[i] == x;
                if i < pk.props(rs.round).len() && pk.props(rs.round)[i] == x {
                    if x.0.message.pol_round != Round::Nil {
                        // the first for its value was the first before
                        let y = pid::<Ctx>(x.0.message);
                        lemma_first_stored::<Ctx>(pk, pk1, p, ok, rs.round, y);
                        lemma_place_id::<Ctx>(pk.props(rs.round), y);
                        assert(pk.props(rs.round)[i].0.message.value.spec_id() == y);
                    }
                    assert(votable::<Ctx>(vk, pk, rs, x));
                    assert(false);
                } else {
                    assert(mux_prop::<Ctx>(vk, rs, m, ok) is Some);
                    assert(l.contains((r, mux_prop::<Ctx>(vk, rs, m, ok)->Some_0)));
                }
            }
        }
    }
}

} // verus!
