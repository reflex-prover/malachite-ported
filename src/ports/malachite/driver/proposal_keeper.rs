//! For storing proposals.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;
use super::super::votekeeper::evidence::MAX_EVIDENCE_PER_VALIDATOR;

verus! {

/// Outcome of storing a proposal in a [`PerRound`] / [`ProposalKeeper`].
///
/// Equivocation is surfaced to the caller rather than recorded by the keeper, matching the
/// convention of the full-proposal keeper in the consensus layer. The caller records the pair
/// via [`ProposalKeeper::record_evidence`].
pub enum StoreProposalResult<Ctx: Context> {
    /// The proposal was stored, or a duplicate proposal message was ignored.
    Stored,
    /// A different proposal from the same validator is already stored for this round, so the
    /// proposer has equivocated. Both proposals are returned so the caller can record evidence.
    Equivocation {
        /// The proposal already stored for this round.
        existing: SignedProposal<Ctx>,
        /// The conflicting proposal, from the same validator.
        conflicting: SignedProposal<Ctx>,
    },
}

/// The stored proposals of a round, each with its verdict.
pub type Props<Ctx> = Seq<(SignedProposal<Ctx>, Validity)>;

/// Where the message is stored (-1 if nowhere): the first place.
pub open spec fn place<Ctx: Context>(ps: Props<Ctx>, m: Proposal<Ctx>) -> int
    decreases ps.len(),
{
    if ps.len() == 0 { -1 } else {
        let i = place::<Ctx>(ps.drop_last(), m);
        if i >= 0 { i } else if ps.last().0.message == m { ps.len() - 1 } else { -1 }
    }
}

/// Where the first proposal for a value with this id is stored (-1 if nowhere).
pub open spec fn place_id<Ctx: Context>(ps: Props<Ctx>, id: ValueId<Ctx>) -> int
    decreases ps.len(),
{
    if ps.len() == 0 { -1 } else {
        let i = place_id::<Ctx>(ps.drop_last(), id);
        if i >= 0 { i } else if ps.last().0.message.value.spec_id() == id { ps.len() - 1 } else { -1 }
    }
}

pub proof fn lemma_place<Ctx: Context>(ps: Props<Ctx>, m: Proposal<Ctx>)
    ensures
        -1 <= place::<Ctx>(ps, m) < ps.len(),
        place::<Ctx>(ps, m) >= 0 ==> ps[place::<Ctx>(ps, m)].0.message == m,
        forall|j: int| 0 <= j < ps.len() && (place::<Ctx>(ps, m) < 0 || j < place::<Ctx>(ps, m)) ==> (#[trigger] ps[j]).0.message != m,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let d = ps.drop_last();
        lemma_place::<Ctx>(d, m);
        assert forall|j: int| 0 <= j < ps.len() && (place::<Ctx>(ps, m) < 0 || j < place::<Ctx>(ps, m)) implies (#[trigger] ps[j]).0.message != m by {
            if j < d.len() { assert(d[j] == ps[j]); }
        }
    }
}

pub proof fn lemma_place_id<Ctx: Context>(ps: Props<Ctx>, id: ValueId<Ctx>)
    ensures
        -1 <= place_id::<Ctx>(ps, id) < ps.len(),
        place_id::<Ctx>(ps, id) >= 0 ==> ps[place_id::<Ctx>(ps, id)].0.message.value.spec_id() == id,
        forall|j: int| 0 <= j < ps.len() && (place_id::<Ctx>(ps, id) < 0 || j < place_id::<Ctx>(ps, id)) ==> (#[trigger] ps[j]).0.message.value.spec_id() != id,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let d = ps.drop_last();
        lemma_place_id::<Ctx>(d, id);
        assert forall|j: int| 0 <= j < ps.len() && (place_id::<Ctx>(ps, id) < 0 || j < place_id::<Ctx>(ps, id)) implies (#[trigger] ps[j]).0.message.value.spec_id() != id by {
            if j < d.len() { assert(d[j] == ps[j]); }
        }
    }
}

/// The message is stored with this verdict already.
pub open spec fn known<Ctx: Context>(ps: Props<Ctx>, m: Proposal<Ctx>, ok: Validity) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).0.message == m && ps[i].1 == ok
}

/// The stored proposals after `p` arrives: a message is stored once, and its verdict only goes from invalid to valid.
pub open spec fn stored<Ctx: Context>(ps: Props<Ctx>, p: SignedProposal<Ctx>, ok: Validity) -> Props<Ctx> {
    let i = place::<Ctx>(ps, p.message);
    if known::<Ctx>(ps, p.message, ok) { ps }
    else if i < 0 { ps.push((p, ok)) }
    else if ok == Validity::Valid { ps.update(i, (ps[i].0, ok)) }
    else { ps }
}

/// What storing `p` says of its proposer.
pub open spec fn stored_result<Ctx: Context>(ps: Props<Ctx>, p: SignedProposal<Ctx>, ok: Validity) -> StoreProposalResult<Ctx> {
    let after = stored::<Ctx>(ps, p, ok);
    if known::<Ctx>(ps, p.message, ok) || after.len() <= 1 || after[0].0.message == p.message { StoreProposalResult::Stored }
    else { StoreProposalResult::Equivocation { existing: after[0].0, conflicting: p } }
}

/// The proposals received in a given round, if any.
pub struct PerRound<Ctx: Context> {
    /// The proposals received in a given round (proposal.round) if any.
    pub proposals: Vec<(SignedProposal<Ctx>, Validity)>,
}

/// All the stored proposals come from one validator.
pub open spec fn one_proposer<Ctx: Context>(ps: Props<Ctx>, p: SignedProposal<Ctx>) -> bool {
    ps.len() > 0 ==> ps[0].0.message.validator_address == p.message.validator_address
}

impl<Ctx: Context> PerRound<Ctx> {
    // [port, T9]
    pub fn default() -> (r: Self)
        ensures r.proposals@ == Seq::<(SignedProposal<Ctx>, Validity)>::empty(),
    {
        let r = PerRound { proposals: Vec::new() };
        assert(r.proposals@ =~= Seq::empty());
        r
    }

    /// Return the first proposal and its validity that matches the given value_id, if any.
    // [port, T1, T8, T9]
    fn get_first_proposal_and_validity(&self, value_id: ValueId<Ctx>) -> (r: Option<&(SignedProposal<Ctx>, Validity)>)
        ensures match r {
            Some(x) => place_id::<Ctx>(self.proposals@, value_id) >= 0 && *x == self.proposals@[place_id::<Ctx>(self.proposals@, value_id)],
            None => place_id::<Ctx>(self.proposals@, value_id) < 0,
        },
    {
        let mut i: usize = 0;
        while i < self.proposals.len()
            invariant 0 <= i <= self.proposals@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.proposals@[j]).0.message.value.spec_id() != value_id,
            decreases self.proposals@.len() - i,
        {
            if self.proposals[i].0.message.value().id().eq(&value_id) {
                proof { lemma_place_id::<Ctx>(self.proposals@, value_id); }
                return Some(&self.proposals[i]);
            }
            i += 1;
        }
        proof { lemma_place_id::<Ctx>(self.proposals@, value_id); }
        None
    }

    /// Return the first proposal, if any, without validity.
    // [port, T8]
    fn get_first_proposal(&self) -> (r: Option<&SignedProposal<Ctx>>)
        ensures match r { Some(p) => self.proposals@.len() > 0 && *p == self.proposals@[0].0, None => self.proposals@.len() == 0 },
    { if self.proposals.len() > 0 { Some(&self.proposals[0].0) } else { None } }

    /// Returns all proposals and their validities.
    // [port, T9]
    pub fn get_proposals_and_validities(&self) -> (r: &Vec<(SignedProposal<Ctx>, Validity)>)
        ensures *r == self.proposals,
    { &self.proposals }

    /// Add a proposal to this round, checking for conflicts.
    ///
    /// All proposals must come from the same validator (proposer).
    /// If a proposal comes from a different validator than the first,
    /// this is considered a calling code bug and the function will panic.
    ///
    /// - Stores each unique proposal message once.
    /// - Returns [`StoreProposalResult::Equivocation`] if equivocation is detected from the
    ///   **same** validator.
    /// - Panics if proposals come from **different validators**.
    pub fn add(&mut self, proposal: SignedProposal<Ctx>, validity: Validity) -> (r: StoreProposalResult<Ctx>)
        requires one_proposer::<Ctx>(old(self).proposals@, proposal),
        ensures
            self.proposals@ == stored::<Ctx>(old(self).proposals@, proposal, validity),
            r == stored_result::<Ctx>(old(self).proposals@, proposal, validity),
    {
        // Signatures are not part of proposal identity.
        if self.contains_message_with_validity(&proposal, validity) {
            return StoreProposalResult::Stored;
        }

        // Ensure all proposals come from the same validator
        self.verify_same_validator(&proposal);

        // Update existing proposal or add new one
        // [port, T6] upstream changes the validity in place (`proposal_validity_mut`)
        match self.proposal_place(&proposal) {
            Some(i) => {
                let existing_validity = Self::update_validity(&proposal, self.proposals[i].1, validity);
                let p = self.proposals[i].0.clone();
                let ghost ps = self.proposals@;
                self.proposals.set(i, (p, existing_validity));
                assert(self.proposals@ =~= stored::<Ctx>(ps, proposal, validity)) by {
                    lemma_place::<Ctx>(ps, proposal.message);
                    assert(ps[i as int].0.message == proposal.message);
                    assert(ps[i as int].1 != validity);
                }
            }
            None => {
                self.proposals.push((proposal.clone(), validity));
            }
        }

        // Check for equivocation (multiple distinct proposals)
        self.check_equivocation(proposal)
    }

    // [port, T8, T9]
    fn contains_message_with_validity(&self, proposal: &SignedProposal<Ctx>, validity: Validity) -> (b: bool)
        ensures b == known::<Ctx>(self.proposals@, proposal.message, validity),
    {
        let mut i: usize = 0;
        while i < self.proposals.len()
            invariant 0 <= i <= self.proposals@.len(), forall|j: int| 0 <= j < i ==> !((#[trigger] self.proposals@[j]).0.message == proposal.message && self.proposals@[j].1 == validity),
            decreases self.proposals@.len() - i,
        {
            let (p, v) = &self.proposals[i];
            if p.message.eq(&proposal.message) && *v == validity {
                assert(self.proposals@[i as int].0.message == proposal.message);
                return true;
            }
            i += 1;
        }
        false
    }

    /// Panics if the proposals come from different validators: excluded here.
    // [port, T8, T11]
    fn verify_same_validator(&self, proposal: &SignedProposal<Ctx>)
        requires one_proposer::<Ctx>(self.proposals@, *proposal),
    {
        if let Some(first) = self.get_first_proposal() {
            assert(first.message.validator_address == proposal.message.validator_address);
        }
    }

    // [port, T6]
    fn proposal_place(&self, proposal: &SignedProposal<Ctx>) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.proposals@.len() && i == place::<Ctx>(self.proposals@, proposal.message), None => place::<Ctx>(self.proposals@, proposal.message) < 0 },
    {
        let mut i: usize = 0;
        while i < self.proposals.len()
            invariant 0 <= i <= self.proposals@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.proposals@[j]).0.message != proposal.message,
            decreases self.proposals@.len() - i,
        {
            if self.proposals[i].0.message.eq(&proposal.message) {
                proof { lemma_place::<Ctx>(self.proposals@, proposal.message); }
                return Some(i);
            }
            i += 1;
        }
        proof { lemma_place::<Ctx>(self.proposals@, proposal.message); }
        None
    }

    // [port, T6, T9]
    fn update_validity(proposal: &SignedProposal<Ctx>, current: Validity, new: Validity) -> (r: Validity)
        ensures r == (if current == Validity::Invalid && new == Validity::Valid { new } else { current }),
    {
        match (current, new) {
            // Application changed its mind on proposal's validity: Invalid --> Valid
            (Validity::Invalid, Validity::Valid) => new,
            // Application changed its mind on proposal's validity: Valid --> Invalid; this should not happen
            (Validity::Valid, Validity::Invalid) => current,
            // Same validity, no action needed
            _ => current,
        }
    }

    // [port, T11]
    fn check_equivocation(&self, proposal: SignedProposal<Ctx>) -> (r: StoreProposalResult<Ctx>)
        ensures r == (if self.proposals@.len() > 1 && self.proposals@[0].0.message != proposal.message { StoreProposalResult::Equivocation { existing: self.proposals@[0].0, conflicting: proposal } } else { StoreProposalResult::<Ctx>::Stored }),
    {
        if self.proposals.len() > 1 {
            let existing = self.get_first_proposal().unwrap().clone();

            // [fix F2] the round's first proposal again, with another verdict: not a second proposal
            if existing.message.eq(&proposal.message) { return StoreProposalResult::Stored; }

            StoreProposalResult::Equivocation { existing, conflicting: proposal }
        } else {
            StoreProposalResult::Stored
        }
    }
}

/// Keeps track of proposals.
pub struct ProposalKeeper<Ctx: Context> {
    /// The proposal for each round.
    pub per_round: VecMap<Round, PerRound<Ctx>>,

    /// Evidence of equivocation.
    pub evidence: EvidenceMap<Ctx>,
}

impl<Ctx: Context> ProposalKeeper<Ctx> {
    pub open spec fn wf(&self) -> bool { self.per_round.wf() && self.evidence.wf() }

    /// The proposals stored for a round.
    pub open spec fn props(&self, r: Round) -> Props<Ctx> {
        match self.per_round.spec_get(r) { Some(p) => p.proposals@, None => Seq::empty() }
    }

    /// Create a new `ProposalKeeper` instance
    // [port, T5, T9]
    pub fn new() -> (r: Self)
        ensures
            r.wf(), forall|q: Round| #[trigger] r.props(q) == Seq::<(SignedProposal<Ctx>, Validity)>::empty(),
            forall|a: Ctx::Address| #[trigger] r.evidence.pairs(a) == Seq::<DoubleProposal<Ctx>>::empty(),
    { ProposalKeeper { per_round: VecMap::new(), evidence: EvidenceMap::new() } }

    /// Returns the proposal and its validity for the round, matching the value_id, if any.
    // [port, T8]
    pub fn get_proposal_and_validity_for_round_and_value(&self, round: Round, value_id: ValueId<Ctx>) -> (r: Option<&(SignedProposal<Ctx>, Validity)>)
        requires self.wf(),
        ensures match r {
            Some(x) => place_id::<Ctx>(self.props(round), value_id) >= 0 && *x == self.props(round)[place_id::<Ctx>(self.props(round), value_id)],
            None => place_id::<Ctx>(self.props(round), value_id) < 0,
        },
    {
        match self.per_round.get(&round) {
            Some(round_info) => round_info.get_first_proposal_and_validity(value_id),
            None => None,
        }
    }

    /// Returns all proposals and their validities for the round, if any.
    /// [port, T9] a copy, where upstream lends a slice
    // [port, T8]
    pub fn get_proposals_and_validities_for_round(&self, round: Round) -> (r: Vec<(SignedProposal<Ctx>, Validity)>)
        requires self.wf(),
        ensures r@ == self.props(round),
    {
        let mut out: Vec<(SignedProposal<Ctx>, Validity)> = Vec::new();
        match self.per_round.get(&round) {
            Some(round_info) => {
                let ps = round_info.get_proposals_and_validities();
                let mut i: usize = 0;
                while i < ps.len()
                    invariant 0 <= i <= ps@.len(), out@ == ps@.take(i as int),
                    decreases ps@.len() - i,
                {
                    out.push((ps[i].0.clone(), ps[i].1));
                    i += 1;
                    assert(out@ =~= ps@.take(i as int));
                }
                assert(ps@.take(i as int) =~= ps@);
            },
            None => { assert(out@ =~= Seq::empty()); },
        }
        out
    }

    /// Return the evidence of equivocation.
    pub fn evidence(&self) -> (r: &EvidenceMap<Ctx>) ensures *r == self.evidence { &self.evidence }

    /// Remove and return all recorded evidence.
    // [port, T4]
    pub fn take_evidence(&mut self) -> (r: EvidenceMap<Ctx>)
        requires old(self).wf(),
        ensures r == old(self).evidence, self.wf(), self.per_round == old(self).per_round, forall|a: Ctx::Address| #[trigger] self.evidence.pairs(a) == Seq::<DoubleProposal<Ctx>>::empty(),
    { replace(&mut self.evidence, EvidenceMap::new()) }

    /// Store a proposal, returning whether it revealed an equivocation.
    ///
    /// On [`StoreProposalResult::Equivocation`] the caller records the surfaced pair via
    /// [`record_evidence`](Self::record_evidence).
    // [port, T8, T9]
    pub fn store_proposal(&mut self, proposal: SignedProposal<Ctx>, validity: Validity) -> (r: StoreProposalResult<Ctx>)
        requires old(self).wf(), one_proposer::<Ctx>(old(self).props(proposal.message.round), proposal),
        ensures
            self.wf(), self.evidence == old(self).evidence,
            self.props(proposal.message.round) == stored::<Ctx>(old(self).props(proposal.message.round), proposal, validity),
            forall|q: Round| q != proposal.message.round ==> #[trigger] self.props(q) == old(self).props(q),
            r == stored_result::<Ctx>(old(self).props(proposal.message.round), proposal, validity),
    {
        let round = proposal.message.round();
        // [port, T6] upstream: `entry(..).or_default().add(..)`
        let mut per_round = match self.per_round.remove(&round) { Some(p) => p, None => PerRound::default() };
        let r = per_round.add(proposal, validity);
        self.per_round.insert(round, per_round);
        proof {
            assert forall|q: Round| q != round implies #[trigger] self.props(q) == old(self).props(q) by {
                assert(self.per_round.spec_get(q) == old(self).per_round.spec_get(q));
            }
        }
        r
    }

    /// Record a pair of equivocating proposals directly in the evidence map.
    ///
    /// Callers record evidence here after [`store_proposal`](Self::store_proposal) returns a
    /// [`StoreProposalResult::Equivocation`], or when an upstream layer detects equivocation for
    /// two proposals that share a value id but differ in another field (such as `pol_round`) and
    /// filters the conflicting one before it reaches the per-round store.
    /// [`EvidenceMap::add`] deduplicates and caps evidence per validator.
    ///
    /// Returns `true` when the pair was retained, or `false` when it was already present or the
    /// per-validator cap was reached.
    // [port, T12]
    pub fn record_evidence(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (retained: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.per_round == old(self).per_round, evidence_added::<Ctx>(old(self).evidence, self.evidence, existing, conflicting, retained),
            forall|q: Round| #[trigger] self.props(q) == old(self).props(q),
    { self.evidence.add(existing, conflicting) }
}

/// Keeps track of evidence of equivocation.
pub struct EvidenceMap<Ctx: Context> {
    pub map: VecMap<Ctx::Address, Vec<DoubleProposal<Ctx>>>,
}

/// Two different proposals of `a`, for one height and round.
pub open spec fn proposed_twice<Ctx: Context>(p: DoubleProposal<Ctx>, a: Ctx::Address) -> bool {
    &&& p.0.message.validator_address == a && p.1.message.validator_address == a
    &&& p.0.message.height == p.1.message.height && p.0.message.round == p.1.message.round
    &&& p.0.message != p.1.message
}

/// The pair of messages is there, in either order. Signatures do not count.
pub open spec fn has_messages<Ctx: Context>(p: Seq<DoubleProposal<Ctx>>, a: Proposal<Ctx>, b: Proposal<Ctx>) -> bool {
    exists|i: int| 0 <= i < p.len() && (((#[trigger] p[i]).0.message == a && p[i].1.message == b) || (p[i].0.message == b && p[i].1.message == a))
}

/// The evidence after one more pair: a pair is kept once, against the second proposal's validator, and at most three are.
pub open spec fn evidence_added<Ctx: Context>(e: EvidenceMap<Ctx>, e_: EvidenceMap<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>, retained: bool) -> bool {
    let a = y.message.validator_address;
    &&& retained == !(has_messages::<Ctx>(e.pairs(a), x.message, y.message) || e.pairs(a).len() >= MAX_EVIDENCE_PER_VALIDATOR)
    &&& e_.pairs(a) == (if retained { e.pairs(a).push((x, y)) } else { e.pairs(a) })
    &&& forall|b: Ctx::Address| b != a ==> #[trigger] e_.pairs(b) == e.pairs(b)
}

impl<Ctx: Context> EvidenceMap<Ctx> {
    /// The pairs kept against a validator.
    pub open spec fn pairs(&self, a: Ctx::Address) -> Seq<DoubleProposal<Ctx>> {
        match self.map.spec_get(a) { Some(v) => v@, None => Seq::empty() }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.map.wf()
        &&& forall|a: Ctx::Address| (#[trigger] self.pairs(a)).len() <= MAX_EVIDENCE_PER_VALIDATOR
        // a validator is listed only with a pair against it
        &&& forall|a: Ctx::Address| (#[trigger] self.map.spec_get(a)) matches Some(v) ==> v@.len() > 0
    }

    /// The validators listed.
    pub open spec fn accused(&self) -> Seq<Ctx::Address> { self.map.entries@.map_values(|e: (Ctx::Address, Vec<DoubleProposal<Ctx>>)| e.0) }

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
        ensures r.wf(), forall|a: Ctx::Address| #[trigger] r.pairs(a) == Seq::<DoubleProposal<Ctx>>::empty(), r.map.entries@.len() == 0,
    { EvidenceMap { map: VecMap::new() } }

    /// Return whether or not there is any evidence of equivocation.
    // [port, T5, T9]
    pub fn is_empty(&self) -> (b: bool)
        ensures b == (self.accused().len() == 0),
    { self.map.entries.len() == 0 }

    /// Return the evidence of equivocation for a given address, if any.
    pub fn get(&self, address: &Ctx::Address) -> (r: Option<&Vec<DoubleProposal<Ctx>>>)
        requires self.wf(),
        ensures match r { Some(v) => v@ == self.pairs(*address) && v@.len() > 0, None => self.pairs(*address).len() == 0 },
    { self.map.get(address) }

    /// Add evidence of equivocating proposals, ie. two proposals submitted by the same validator
    /// for the same height and round that differ in any field: a different value, or the same
    /// value with a different `pol_round`, for example.
    /// If evidence for the same pair of proposal messages already exists, it will not be added
    /// again. Once a validator has [`MAX_EVIDENCE_PER_VALIDATOR`] recorded pairs, further pairs
    /// from that validator are dropped.
    ///
    /// Returns `true` when the pair was retained, or `false` when it was already present or the
    /// per-validator cap was reached.
    // [port, T1, T8, T9]
    pub fn add(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (retained: bool)
        requires old(self).wf(),
        ensures self.wf(), evidence_added::<Ctx>(*old(self), *self, existing, conflicting, retained),
    {
        // [port, T7] upstream's `debug_assert_eq!` of the two addresses is not in a release build
        let ghost a0 = conflicting.message.validator_address;
        let ghost p0 = self.pairs(a0);
        // [port, T6] upstream changes the entry in place (`get_mut`)
        let r = match self.map.remove(conflicting.message.validator_address()) {
            Some(evidence) => {
                let mut evidence = evidence;
                // Check if this proposal-message pair already exists in either order.
                let mut already_exists = false;
                let mut i: usize = 0;
                while i < evidence.len() && !already_exists
                    invariant
                        0 <= i <= evidence@.len(), evidence@ == p0,
                        already_exists == exists|j: int| 0 <= j < i && (((#[trigger] p0[j]).0.message == existing.message && p0[j].1.message == conflicting.message)
                            || (p0[j].0.message == conflicting.message && p0[j].1.message == existing.message)),
                    decreases evidence@.len() - i,
                {
                    let (e, c) = &evidence[i];
                    let here = (e.message.eq(&existing.message) && c.message.eq(&conflicting.message))
                        || (e.message.eq(&conflicting.message) && c.message.eq(&existing.message));
                    already_exists = here;
                    assert(here == ((p0[i as int].0.message == existing.message && p0[i as int].1.message == conflicting.message)
                        || (p0[i as int].0.message == conflicting.message && p0[i as int].1.message == existing.message)));
                    i += 1;
                }
                assert(already_exists == has_messages::<Ctx>(p0, existing.message, conflicting.message));

                let address = conflicting.message.validator_address().clone();
                let retained = !(already_exists || evidence.len() >= MAX_EVIDENCE_PER_VALIDATOR);
                if retained {
                    evidence.push((existing, conflicting));
                }
                self.map.insert(address, evidence);
                retained
            },
            None => {
                let address = conflicting.message.validator_address().clone();
                let mut evidence: Vec<DoubleProposal<Ctx>> = Vec::new();
                evidence.push((existing, conflicting));
                assert(evidence@ =~= p0.push((existing, conflicting)));
                self.map.insert(address, evidence);
                true
            },
        };
        proof {
            assert forall|a: Ctx::Address| a != a0 implies #[trigger] self.pairs(a) == old(self).pairs(a) by {
                assert(self.map.spec_get(a) == old(self).map.spec_get(a));
            }
            assert(self.map.spec_get(a0) is Some);
            assert forall|a: Ctx::Address| (#[trigger] self.pairs(a)).len() <= MAX_EVIDENCE_PER_VALIDATOR by {
                assert(old(self).pairs(a).len() <= MAX_EVIDENCE_PER_VALIDATOR);
                if a != a0 { assert(self.pairs(a) == old(self).pairs(a)); }
            }
            assert forall|a: Ctx::Address| (#[trigger] self.map.spec_get(a)) matches Some(v) ==> v@.len() > 0 by {
                if a != a0 { assert(self.map.spec_get(a) == old(self).map.spec_get(a)); } else { assert(old(self).map.spec_get(a0) matches Some(v) ==> v@.len() > 0); }
            }
        }
        r
    }

    /// Return the number of addresses with recorded proposal equivocations.
    // [port, T5]
    pub fn len(&self) -> (r: usize)
        ensures r == self.accused().len(),
    { self.map.entries.len() }
}

} // verus!
