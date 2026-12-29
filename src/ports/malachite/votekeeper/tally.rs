//! What the counters count, said over the votes that are stored: the exact voting power of the validators whose stored
//! vote it is.
use vstd::prelude::*;
use super::super::types::*;
use crate::protocol::Tendermint::types::{power, total, quorum, lemma_power_mono, lemma_power_ext, lemma_power_and_or};

verus! {

/// `v` is a vote of validator `a` of type `k`.
pub open spec fn is_vote<Ctx: Context>(v: SignedVote<Ctx>, k: VoteType, a: Ctx::Address) -> bool {
    v.message.typ == k && v.message.validator_address == a
}

/// A validator has one stored vote of each type, at most.
pub open spec fn one_each<Ctx: Context>(kv: Seq<SignedVote<Ctx>>) -> bool {
    forall|i: int, j: int| 0 <= i < kv.len() && 0 <= j < kv.len() && i != j ==>
        !((#[trigger] kv[i]).message.typ == (#[trigger] kv[j]).message.typ && kv[i].message.validator_address == kv[j].message.validator_address)
}

/// The stored vote of `a` of type `k` is for `id`.
pub open spec fn casts<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a) && kv[i].message.value == id
}

/// `a` has a stored vote of type `k`.
pub open spec fn voted<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a)
}

/// `a` has a stored vote.
pub open spec fn seen<Ctx: Context>(kv: Seq<SignedVote<Ctx>>) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < kv.len() && (#[trigger] kv[i]).message.validator_address == a
}

/// The voting power behind `id` among the stored votes of type `k`.
pub open spec fn tally<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> nat {
    power(vals, casts::<Ctx>(kv, k, id))
}

/// The voting power behind anything among the stored votes of type `k`.
pub open spec fn tally_any<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType) -> nat {
    power(vals, voted::<Ctx>(kv, k))
}

/// No address is in `vals` twice.
pub open spec fn distinct<A>(vals: Seq<(A, nat)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < vals.len() ==> (#[trigger] vals[i]).0 != (#[trigger] vals[j]).0
}

/// `a` is a validator with voting power `w`.
pub open spec fn weighs<A>(vals: Seq<(A, nat)>, a: A, w: nat) -> bool {
    exists|i: int| 0 <= i < vals.len() && #[trigger] vals[i] == (a, w)
}

pub open spec fn member<A>(vals: Seq<(A, nat)>, a: A) -> bool {
    exists|i: int| 0 <= i < vals.len() && (#[trigger] vals[i]).0 == a
}

pub proof fn lemma_powers<A: Leaf, S: ValidatorSet<A>>(s: &S)
    ensures
        distinct(powers(s.vals())), total(powers(s.vals())) <= u64::MAX,
        powers(s.vals()).len() == s.vals().len(),
        forall|i: int| 0 <= i < s.vals().len() ==> #[trigger] powers(s.vals())[i] == (s.vals()[i].address, s.vals()[i].voting_power as nat),
{
    s.law();
    let p = powers(s.vals());
    assert forall|i: int, j: int| 0 <= i < j < p.len() implies (#[trigger] p[i]).0 != (#[trigger] p[j]).0 by {
        assert(s.vals()[i].address != s.vals()[j].address);
    }
}

/// What a member of `p` weighs is part of `p`'s power.
pub proof fn lemma_power_has<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, a: A, w: nat)
    requires weighs(vals, a, w), p(a),
    ensures power(vals, p) >= w,
    decreases vals.len(),
{
    let i = choose|i: int| 0 <= i < vals.len() && #[trigger] vals[i] == (a, w);
    if i < vals.len() - 1 {
        assert(vals.drop_last()[i] == (a, w));
        lemma_power_has(vals.drop_last(), p, a, w);
    }
}

/// No power is more than the total.
pub proof fn lemma_power_le<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool)
    ensures power(vals, p) <= total(vals),
{
    lemma_power_mono(vals, p, |a: A| true);
}

/// `q` is `p` and the validator `a`, who was not in `p`.
pub proof fn lemma_power_insert<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool, a: A, w: nat)
    requires distinct(vals), weighs(vals, a, w), !p(a), forall|x: A| #[trigger] q(x) == (p(x) || x == a),
    ensures power(vals, q) == power(vals, p) + w,
    decreases vals.len(),
{
    let i = choose|i: int| 0 <= i < vals.len() && #[trigger] vals[i] == (a, w);
    let d = vals.drop_last();
    assert(distinct(d)) by {
        assert forall|i: int, j: int| 0 <= i < j < d.len() implies (#[trigger] d[i]).0 != (#[trigger] d[j]).0 by { assert(vals[i].0 != vals[j].0); }
    }
    if i == vals.len() - 1 {
        assert forall|j: int| 0 <= j < d.len() implies p((#[trigger] d[j]).0) == q(d[j].0) by { assert(vals[j].0 != vals[i].0); assert(q(d[j].0) == (p(d[j].0) || d[j].0 == a)); }
        lemma_power_ext(d, p, q);
        assert(q(a) == (p(a) || a == a));
    } else {
        assert(d[i] == (a, w));
        lemma_power_insert(d, p, q, a, w);
        assert(vals.last().0 != a) by { assert(vals[i].0 != vals[vals.len() - 1].0); }
        assert(q(vals.last().0) == (p(vals.last().0) || vals.last().0 == a));
    }
}

/// `q` has whoever `p` has, and beyond them only validators without voting power.
pub proof fn lemma_power_zero<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < vals.len() && p((#[trigger] vals[i]).0) ==> q(vals[i].0),
        forall|i: int| 0 <= i < vals.len() && q((#[trigger] vals[i]).0) && !p(vals[i].0) ==> vals[i].1 == 0,
    ensures power(vals, p) == power(vals, q),
    decreases vals.len(),
{
    if vals.len() > 0 {
        let d = vals.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies d[i] == #[trigger] vals[i] by {}
        assert forall|i: int| 0 <= i < d.len() && p((#[trigger] d[i]).0) implies q(d[i].0) by { assert(vals[i] == d[i]); }
        assert forall|i: int| 0 <= i < d.len() && q((#[trigger] d[i]).0) && !p(d[i].0) implies d[i].1 == 0 by { assert(vals[i] == d[i]); }
        lemma_power_zero(d, p, q);
        assert(vals.last() == vals[vals.len() - 1]);
    }
}

pub proof fn lemma_power_none<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < vals.len() ==> !p((#[trigger] vals[i]).0),
    ensures power(vals, p) == 0,
    decreases vals.len(),
{
    if vals.len() > 0 {
        let d = vals.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !p((#[trigger] d[i]).0) by { assert(vals[i] == d[i]); }
        lemma_power_none(d, p);
        assert(vals.last() == vals[vals.len() - 1]);
    }
}

/// The sum of a map's weights.
pub open spec fn weight_sum<K>(e: Seq<(K, u64)>) -> nat
    decreases e.len(),
{
    if e.len() == 0 { 0 } else { weight_sum(e.drop_last()) + e.last().1 as nat }
}

/// Entries that weigh sets with no validator in common add up to the weight of all of them.
pub proof fn lemma_weight_sum<A, K>(vals: Seq<(A, nat)>, e: Seq<(K, u64)>, f: spec_fn(K) -> spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).1 == power(vals, f(e[i].0)),
        forall|i: int, j: int, a: A| #![trigger f(e[i].0)(a), f(e[j].0)(a)] 0 <= i < j < e.len() ==> !(f(e[i].0)(a) && f(e[j].0)(a)),
    ensures weight_sum(e) == power(vals, |a: A| exists|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a)),
    decreases e.len(),
{
    let all = |a: A| exists|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
    if e.len() == 0 {
        lemma_power_none(vals, all);
    } else {
        let d = e.drop_last();
        let n = e.len() - 1;
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).1 == power(vals, f(d[i].0)) by { assert(d[i] == e[i]); }
        assert forall|i: int, j: int, a: A| #![trigger f(d[i].0)(a), f(d[j].0)(a)] 0 <= i < j < d.len() implies !(f(d[i].0)(a) && f(d[j].0)(a)) by {
            assert(d[i] == e[i] && d[j] == e[j]);
        }
        lemma_weight_sum(vals, d, f);
        let rest = |a: A| exists|i: int| 0 <= i < d.len() && #[trigger] f(d[i].0)(a);
        let last = f(e[n].0);
        lemma_power_and_or(vals, rest, last);
        assert forall|x: int| 0 <= x < vals.len() implies !(rest((#[trigger] vals[x]).0) && last(vals[x].0)) by {
            let a = vals[x].0;
            if rest(a) && last(a) {
                let i = choose|i: int| 0 <= i < d.len() && #[trigger] f(d[i].0)(a);
                assert(d[i] == e[i]);
                assert(f(e[i].0)(a) && f(e[n].0)(a));
            }
        }
        lemma_power_none(vals, |a: A| rest(a) && last(a));
        assert forall|x: int| 0 <= x < vals.len() implies (rest((#[trigger] vals[x]).0) || last(vals[x].0)) == all(vals[x].0) by {
            let a = vals[x].0;
            if rest(a) {
                let i = choose|i: int| 0 <= i < d.len() && #[trigger] f(d[i].0)(a);
                assert(d[i] == e[i]);
                assert(f(e[i].0)(a));
            }
            if last(a) { assert(f(e[n].0)(a)); }
            if all(a) {
                let i = choose|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
                if i < n { assert(d[i] == e[i]); assert(f(d[i].0)(a)); }
            }
        }
        lemma_power_ext(vals, |a: A| rest(a) || last(a), all);
    }
}

// ---------------------------------------------------------------
// Storing a vote
// ---------------------------------------------------------------

/// Where the stored vote of `a` of type `k` is (-1 if nowhere).
pub open spec fn idx<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType, a: Ctx::Address) -> int
    decreases kv.len(),
{
    if kv.len() == 0 { -1 } else if is_vote::<Ctx>(kv.last(), k, a) { kv.len() - 1 } else { idx::<Ctx>(kv.drop_last(), k, a) }
}

pub proof fn lemma_idx<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, k: VoteType, a: Ctx::Address)
    ensures
        -1 <= idx::<Ctx>(kv, k, a) < kv.len(),
        idx::<Ctx>(kv, k, a) >= 0 ==> is_vote::<Ctx>(kv[idx::<Ctx>(kv, k, a)], k, a),
        idx::<Ctx>(kv, k, a) < 0 ==> forall|i: int| 0 <= i < kv.len() ==> !#[trigger] is_vote::<Ctx>(kv[i], k, a),
        one_each::<Ctx>(kv) ==> forall|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a) ==> i == idx::<Ctx>(kv, k, a),
    decreases kv.len(),
{
    if kv.len() > 0 && !is_vote::<Ctx>(kv.last(), k, a) {
        let d = kv.drop_last();
        lemma_idx::<Ctx>(d, k, a);
        assert forall|i: int| 0 <= i < kv.len() && idx::<Ctx>(kv, k, a) < 0 implies !#[trigger] is_vote::<Ctx>(kv[i], k, a) by {
            if i < d.len() { assert(d[i] == kv[i]); }
        }
    }
}

/// The two votes conflict: same validator, same type, different values.
pub open spec fn conflicts<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>) -> bool {
    let i = idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
    i >= 0 && kv[i].message.value != v.message.value
}

/// The stored votes after `v` arrives: the first vote of a validator stays, unless `v` comes with a certificate
/// (`over`) and says something else, or is the same vote with an extension the stored one lacks.
pub open spec fn added<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, over: bool) -> Seq<SignedVote<Ctx>> {
    let i = idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
    if i < 0 { kv.push(v) }
    else if kv[i].message.value != v.message.value { if over { kv.update(i, v) } else { kv } }
    else if kv[i].message.extension is None && v.message.extension is Some { kv.update(i, v) }
    else { kv }
}

pub proof fn lemma_added<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, over: bool)
    requires one_each::<Ctx>(kv),
    ensures
        one_each::<Ctx>(added::<Ctx>(kv, v, over)),
        forall|i: int| 0 <= i < added::<Ctx>(kv, v, over).len() ==> (#[trigger] added::<Ctx>(kv, v, over)[i]) == v || kv.contains(added::<Ctx>(kv, v, over)[i]),
        // whoever voted still did
        forall|k: VoteType, a: Ctx::Address| #[trigger] voted::<Ctx>(added::<Ctx>(kv, v, over), k)(a) == (voted::<Ctx>(kv, k)(a) || (k == v.message.typ && a == v.message.validator_address)),
        forall|a: Ctx::Address| #[trigger] seen::<Ctx>(added::<Ctx>(kv, v, over))(a) == (seen::<Ctx>(kv)(a) || a == v.message.validator_address),
        // and said what they said, but for the vote that changed
        forall|k: VoteType, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address| #[trigger] casts::<Ctx>(added::<Ctx>(kv, v, over), k, id)(a) ==
            (if is_vote::<Ctx>(v, k, a) && (over || idx::<Ctx>(kv, v.message.typ, v.message.validator_address) < 0) { id == v.message.value } else { casts::<Ctx>(kv, k, id)(a) }),
{
    let k0 = v.message.typ;
    let a0 = v.message.validator_address;
    let n = idx::<Ctx>(kv, k0, a0);
    let kv2 = added::<Ctx>(kv, v, over);
    lemma_idx::<Ctx>(kv, k0, a0);
    assert forall|i: int| 0 <= i < kv2.len() implies (#[trigger] kv2[i]) == v || kv.contains(kv2[i]) by {
        if i < kv.len() && kv2[i] != v { assert(kv2[i] == kv[i]); }
    }
    assert(one_each::<Ctx>(kv2)) by {
        assert forall|i: int, j: int| 0 <= i < kv2.len() && 0 <= j < kv2.len() && i != j implies
            !((#[trigger] kv2[i]).message.typ == (#[trigger] kv2[j]).message.typ && kv2[i].message.validator_address == kv2[j].message.validator_address) by {
            if i < kv.len() && j < kv.len() {
                assert(!(kv[i].message.typ == kv[j].message.typ && kv[i].message.validator_address == kv[j].message.validator_address));
            } else if i < kv.len() {
                assert(!is_vote::<Ctx>(kv[i], k0, a0));
            } else {
                assert(!is_vote::<Ctx>(kv[j], k0, a0));
            }
        }
    }
    assert forall|k: VoteType, a: Ctx::Address| #[trigger] voted::<Ctx>(kv2, k)(a) == (voted::<Ctx>(kv, k)(a) || (k == k0 && a == a0)) by {
        if voted::<Ctx>(kv, k)(a) {
            let i = choose|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a);
            assert(is_vote::<Ctx>(kv2[i], k, a));
        }
        if k == k0 && a == a0 {
            let i = if n < 0 { kv.len() as int } else { n };
            assert(is_vote::<Ctx>(kv2[i], k, a));
        }
        if voted::<Ctx>(kv2, k)(a) {
            let i = choose|i: int| 0 <= i < kv2.len() && #[trigger] is_vote::<Ctx>(kv2[i], k, a);
            if i < kv.len() && kv2[i] == kv[i] { assert(is_vote::<Ctx>(kv[i], k, a)); }
        }
    }
    assert forall|a: Ctx::Address| #[trigger] seen::<Ctx>(kv2)(a) == (seen::<Ctx>(kv)(a) || a == a0) by {
        if seen::<Ctx>(kv)(a) {
            let i = choose|i: int| 0 <= i < kv.len() && (#[trigger] kv[i]).message.validator_address == a;
            assert(kv2[i].message.validator_address == a);
        }
        if a == a0 {
            let i = if n < 0 { kv.len() as int } else { n };
            assert(kv2[i].message.validator_address == a);
        }
        if seen::<Ctx>(kv2)(a) {
            let i = choose|i: int| 0 <= i < kv2.len() && (#[trigger] kv2[i]).message.validator_address == a;
            if i < kv.len() { assert(kv[i].message.validator_address == a); }
        }
    }
    assert forall|k: VoteType, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address| #[trigger] casts::<Ctx>(kv2, k, id)(a) ==
        (if is_vote::<Ctx>(v, k, a) && (over || n < 0) { id == v.message.value } else { casts::<Ctx>(kv, k, id)(a) }) by {
        lemma_idx::<Ctx>(kv, k, a);
        lemma_idx::<Ctx>(kv2, k, a);
        if casts::<Ctx>(kv, k, id)(a) {
            let i = choose|i: int| 0 <= i < kv.len() && #[trigger] is_vote::<Ctx>(kv[i], k, a) && kv[i].message.value == id;
            assert(is_vote::<Ctx>(kv2[i], k, a));
        }
        if casts::<Ctx>(kv2, k, id)(a) {
            let i = choose|i: int| 0 <= i < kv2.len() && #[trigger] is_vote::<Ctx>(kv2[i], k, a) && kv2[i].message.value == id;
            if i < kv.len() { assert(is_vote::<Ctx>(kv[i], k, a)); }
        }
        if is_vote::<Ctx>(v, k, a) {
            let i = if n < 0 { kv.len() as int } else { n };
            assert(is_vote::<Ctx>(kv2[i], k, a));
        }
    }
}

} // verus!
