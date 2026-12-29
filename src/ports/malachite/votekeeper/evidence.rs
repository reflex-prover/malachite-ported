//! Evidence of equivocation.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;

verus! {

/// Maximum number of equivocation evidence pairs retained per validator.
pub const MAX_EVIDENCE_PER_VALIDATOR: usize = 3;

/// Keeps track of evidence of equivocation.
pub struct EvidenceMap<Ctx: Context> {
    pub map: VecMap<Ctx::Address, Vec<DoubleVote<Ctx>>>,
}

/// SignedMessage equality at the Vote API boundary. The application extension
/// and its signature are outside this key. The stored votes remain intact.
pub open spec fn same_vote<Ctx: Context>(x: SignedVote<Ctx>, y: SignedVote<Ctx>) -> bool {
    &&& x.message.typ == y.message.typ && x.message.height == y.message.height
    &&& x.message.round == y.message.round && x.message.value == y.message.value
    &&& x.message.validator_address == y.message.validator_address && x.signature == y.signature
}

// [port, T1] core-types Vote and SignedMessage equality for the two evidence searches.
pub(crate) fn matches_vote<Ctx: Context>(x: &SignedVote<Ctx>, y: &SignedVote<Ctx>) -> (b: bool)
    ensures b == same_vote::<Ctx>(*x, *y),
{
    let (a, b) = (&x.message, &y.message);
    a.typ == b.typ && a.height.eq(&b.height) && a.round == b.round && a.value.eq(&b.value)
        && a.validator_address.eq(&b.validator_address) && x.signature.eq(&y.signature)
}

pub open spec fn same_pair<Ctx: Context>(p: DoubleVote<Ctx>, a: SignedVote<Ctx>, b: SignedVote<Ctx>) -> bool {
    (same_vote(p.0, a) && same_vote(p.1, b)) || (same_vote(p.0, b) && same_vote(p.1, a))
}

/// The pair is there, in either order.
pub open spec fn has_pair<Ctx: Context>(p: Seq<DoubleVote<Ctx>>, a: SignedVote<Ctx>, b: SignedVote<Ctx>) -> bool {
    exists|j: int| 0 <= j < p.len() && same_pair(#[trigger] p[j], a, b)
}

/// The pairs after one more: a pair is kept once, and at most three are kept.
pub open spec fn with_pair<Ctx: Context>(p: Seq<DoubleVote<Ctx>>, a: SignedVote<Ctx>, b: SignedVote<Ctx>) -> Seq<DoubleVote<Ctx>> {
    if has_pair(p, a, b) || p.len() >= MAX_EVIDENCE_PER_VALIDATOR { p } else { p.push((a, b)) }
}

/// Two votes of `a`, of the same type and round, for different values.
pub open spec fn equivocates<Ctx: Context>(p: DoubleVote<Ctx>, a: Ctx::Address) -> bool {
    &&& p.0.message.validator_address == a && p.1.message.validator_address == a
    &&& p.0.message.typ == p.1.message.typ && p.0.message.round == p.1.message.round
    &&& p.0.message.value != p.1.message.value
}

impl<Ctx: Context> EvidenceMap<Ctx> {
    /// The pairs kept against a validator.
    pub open spec fn pairs(&self, a: Ctx::Address) -> Seq<DoubleVote<Ctx>> {
        match self.map.spec_get(a) { Some(v) => v@, None => Seq::empty() }
    }

    /// Every pair is an equivocation of the validator it is kept against, and at most three are kept.
    pub open spec fn wf(&self) -> bool {
        &&& self.map.wf()
        &&& forall|a: Ctx::Address, i: int| 0 <= i < self.pairs(a).len() ==> equivocates::<Ctx>(#[trigger] self.pairs(a)[i], a)
        &&& forall|a: Ctx::Address| (#[trigger] self.pairs(a)).len() <= MAX_EVIDENCE_PER_VALIDATOR
        // a validator is listed only with a pair against it
        &&& forall|a: Ctx::Address| (#[trigger] self.map.spec_get(a)) matches Some(v) ==> v@.len() > 0
    }

    /// The validators listed.
    pub open spec fn accused(&self) -> Seq<Ctx::Address> { self.map.entries@.map_values(|e: (Ctx::Address, Vec<DoubleVote<Ctx>>)| e.0) }

    /// They are those with a pair against them, each once.
    pub proof fn lemma_accused(&self)
        requires self.wf(),
        ensures
            forall|i: int, j: int| 0 <= i < j < self.accused().len() ==> self.accused()[i] != self.accused()[j],
            forall|a: Ctx::Address| #[trigger] self.accused().contains(a) <==> self.pairs(a).len() > 0,
    {
        let e = self.map.entries@;
        let who = self.accused();
        assert forall|i: int, j: int| 0 <= i < j < who.len() implies who[i] != who[j] by { assert(e[i].0 != e[j].0); }
        assert forall|a: Ctx::Address| #[trigger] who.contains(a) <==> self.pairs(a).len() > 0 by {
            lemma_find(e, a);
            if who.contains(a) {
                let i = choose|i: int| 0 <= i < who.len() && who[i] == a;
                assert(e[i].0 == a);
                assert(self.map.spec_get(a) is Some);
            }
            if self.pairs(a).len() > 0 { assert(who[find(e, a)] == a); }
        }
    }

    /// Create a new `EvidenceMap` instance.
    // [port, T5, T9]
    pub fn new() -> (r: Self)
        ensures r.wf(), forall|a: Ctx::Address| #[trigger] r.pairs(a) == Seq::<DoubleVote<Ctx>>::empty(), r.map.entries@.len() == 0,
    { EvidenceMap { map: VecMap::new() } }

    /// Return whether or not there is any evidence of equivocation.
    // [port, T5, T9]
    pub fn is_empty(&self) -> (b: bool)
        ensures b == (self.accused().len() == 0),
    { self.map.entries.len() == 0 }

    /// Return the evidence of equivocation for a given address, if any.
    pub fn get(&self, address: &Ctx::Address) -> (r: Option<&Vec<DoubleVote<Ctx>>>)
        requires self.wf(),
        ensures match r { Some(v) => v@ == self.pairs(*address) && v@.len() > 0, None => self.pairs(*address).len() == 0 },
    { self.map.get(address) }

    /// Whether evidence for `address` has reached [`MAX_EVIDENCE_PER_VALIDATOR`].
    // [port, T8]
    pub fn is_full(&self, address: &Ctx::Address) -> (b: bool)
        requires self.wf(),
        ensures b == (self.pairs(*address).len() >= MAX_EVIDENCE_PER_VALIDATOR),
    { match self.get(address) { Some(pairs) => pairs.len() >= MAX_EVIDENCE_PER_VALIDATOR, None => false } }

    /// Add evidence of equivocating votes, ie. two votes submitted by the same validator,
    /// but with different values but for the same height and round.
    /// Once a validator has [`MAX_EVIDENCE_PER_VALIDATOR`] recorded pairs, further distinct
    /// pairs from that validator are dropped.
    // [port, T1, T7, T8, T9]
    pub fn add(&mut self, existing: SignedVote<Ctx>, conflicting: SignedVote<Ctx>)
        requires old(self).wf(), equivocates::<Ctx>((existing, conflicting), conflicting.message.validator_address),
        ensures
            self.wf(),
            self.pairs(conflicting.message.validator_address) == with_pair(old(self).pairs(conflicting.message.validator_address), existing, conflicting),
            forall|a: Ctx::Address| a != conflicting.message.validator_address ==> #[trigger] self.pairs(a) == old(self).pairs(a),
    {
        let ghost a0 = conflicting.message.validator_address;
        let ghost p0 = self.pairs(a0);
        // [port, T6] upstream changes the entry in place (`get_mut`)
        match self.map.remove(conflicting.message.validator_address()) {
            Some(evidence) => {
                let mut evidence = evidence;
                // Check if this evidence already exists (in either order)
                let mut already_exists = false;
                let mut i: usize = 0;
                while i < evidence.len() && !already_exists
                    invariant
                        0 <= i <= evidence@.len(), evidence@ == p0,
                        already_exists == exists|j: int| 0 <= j < i && same_pair(#[trigger] p0[j], existing, conflicting),
                    decreases evidence@.len() - i,
                {
                    let (e, c) = &evidence[i];
                    let here = (matches_vote(e, &existing) && matches_vote(c, &conflicting)) || (matches_vote(e, &conflicting) && matches_vote(c, &existing));
                    already_exists = here;
                    assert(here == same_pair(p0[i as int], existing, conflicting));
                    i += 1;
                }
                assert(already_exists == has_pair(p0, existing, conflicting));
                let address = conflicting.message.validator_address().clone();
                if !already_exists && evidence.len() < MAX_EVIDENCE_PER_VALIDATOR {
                    evidence.push((existing, conflicting));
                }
                self.map.insert(address, evidence);
            },
            None => {
                let address = conflicting.message.validator_address().clone();
                let mut evidence: Vec<DoubleVote<Ctx>> = Vec::new();
                evidence.push((existing, conflicting));
                assert(evidence@ =~= p0.push((existing, conflicting)));
                self.map.insert(address, evidence);
            },
        }
        proof {
            assert forall|a: Ctx::Address| a != a0 implies #[trigger] self.pairs(a) == old(self).pairs(a) by {
                assert(self.map.spec_get(a) == old(self).map.spec_get(a));
            }
            assert(self.map.spec_get(a0) is Some);
            assert forall|a: Ctx::Address, i: int| 0 <= i < self.pairs(a).len() implies equivocates::<Ctx>(#[trigger] self.pairs(a)[i], a) by {
                if a == a0 {
                    if i < p0.len() { assert(self.pairs(a)[i] == old(self).pairs(a0)[i]); }
                } else {
                    assert(self.pairs(a) == old(self).pairs(a));
                }
            }
            assert forall|a: Ctx::Address| (#[trigger] self.pairs(a)).len() <= MAX_EVIDENCE_PER_VALIDATOR by {
                assert(old(self).pairs(a).len() <= MAX_EVIDENCE_PER_VALIDATOR);
                if a != a0 { assert(self.pairs(a) == old(self).pairs(a)); }
            }
            assert forall|a: Ctx::Address| (#[trigger] self.map.spec_get(a)) matches Some(v) ==> v@.len() > 0 by {
                if a != a0 { assert(self.map.spec_get(a) == old(self).map.spec_get(a)); } else { assert(old(self).map.spec_get(a0) matches Some(v) ==> v@.len() > 0); }
            }
        }
    }

    /// Return the number of addresses with recorded vote equivocations.
    // [port, T5]
    pub fn len(&self) -> (r: usize)
        ensures r == self.accused().len(),
    { self.map.entries.len() }
}

} // verus!
