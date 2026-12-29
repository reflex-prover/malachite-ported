//! The host's side of the boundary: a driver, the calls made of it, and what crossed.
//!
//! `Machine` passes every call on to the driver and does nothing else. In ghost state it keeps the driver at every call
//! boundary, each call with what it was given and what it returned, and the two I/O records (`ghost_log_io`): every input
//! that went in, every output that came out. Its functions are the only ones that change these, so whatever the theorem of
//! `exec_bridge` says of a machine's calls is said of calls that the verified driver has really answered.
use vstd::prelude::*;
use super::types::*;
use super::view::*;
use super::votekeeper::evidence::EvidenceMap as VoteEvidenceMap;
use super::driver::input::Input;
use super::driver::output::*;
use super::driver::error::Error;
use super::driver::proposal_keeper::EvidenceMap as ProposalEvidenceMap;
use super::driver::claims::*;
use super::driver::driver::{Driver, begun};
use crate::protocol::ghost_log_io::{IoRec, sent_gains, sent_same, recvd_gains, recvd_same};

verus! {

/// A call that may change the driver, with what it returned.
pub enum Call<Ctx: Context> {
    Process(Input<Ctx>, Result<Vec<Output<Ctx>>, Error<Ctx>>),
    CompareVote(SignedVote<Ctx>, Option<DoubleVote<Ctx>>),
    RecordProposals(SignedProposal<Ctx>, SignedProposal<Ctx>, bool),
    TakeVoteEvidence(VoteEvidenceMap<Ctx>),
    TakeProposalEvidence(ProposalEvidenceMap<Ctx>),
}

/// The call `k` takes the driver from `a` to `b`.
pub open spec fn did<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>) -> bool {
    &&& a.wf() && b.wf()
    &&& match k {
        Call::Process(m, r) => host_ok::<Ctx>(a, m) && processed::<Ctx>(a, m, b, r),
        Call::CompareVote(v, r) => vote_compared::<Ctx>(a, v, b, r),
        Call::RecordProposals(x, y, r) => proposals_recorded::<Ctx>(a, x, y, b, r),
        Call::TakeVoteEvidence(r) => vote_evidence_taken::<Ctx>(a, b, r),
        Call::TakeProposalEvidence(r) => proposal_evidence_taken::<Ctx>(a, b, r),
    }
}

/// The input a call was given.
pub open spec fn input_of<Ctx: Context>(k: Call<Ctx>) -> Seq<Input<Ctx>> { match k { Call::Process(m, _) => seq![m], _ => Seq::empty() } }

/// The outputs a call returned.
pub open spec fn outputs_of<Ctx: Context>(k: Call<Ctx>) -> Seq<Output<Ctx>> { match k { Call::Process(_, Ok(v)) => v@, _ => Seq::empty() } }

pub open spec fn inputs<Ctx: Context>(ks: Seq<Call<Ctx>>) -> Seq<Input<Ctx>>
    decreases ks.len(),
{
    if ks.len() == 0 { Seq::empty() } else { inputs::<Ctx>(ks.drop_last()) + input_of::<Ctx>(ks.last()) }
}

pub open spec fn outputs<Ctx: Context>(ks: Seq<Call<Ctx>>) -> Seq<Output<Ctx>>
    decreases ks.len(),
{
    if ks.len() == 0 { Seq::empty() } else { outputs::<Ctx>(ks.drop_last()) + outputs_of::<Ctx>(ks.last()) }
}

/// A driver's calls at one height, and the driver before each and after the last.
#[verifier::reject_recursive_types(Ctx)]
pub struct Run<Ctx: Context> {
    pub at: Seq<Driver<Ctx>>,
    pub calls: Seq<Call<Ctx>>,
}

impl<Ctx: Context> Run<Ctx> {
    pub open spec fn then(self, k: Call<Ctx>, d: Driver<Ctx>) -> Self { Run { at: self.at.push(d), calls: self.calls.push(k) } }

    /// It begins with a driver that has done nothing, and every call did what the driver claims.
    pub open spec fn ok(self) -> bool {
        &&& self.at.len() == self.calls.len() + 1
        &&& exists|h: Ctx::Height, vs: Ctx::ValidatorSet, a: Ctx::Address, p: spec_fn(int) -> Ctx::Address| #[trigger] begun::<Ctx>(self.at[0], h, vs, a, p)
        &&& forall|x: int| 0 <= x < self.calls.len() ==> did::<Ctx>(self.at[x], #[trigger] self.calls[x], self.at[x + 1])
    }
}

#[verifier::reject_recursive_types(Ctx)]
pub struct Machine<Ctx: Context> {
    pub driver: Driver<Ctx>,
    /// Ghost: the calls made since the height began.
    pub run: Ghost<Run<Ctx>>,
    /// Ghost: every input given since, in order.
    pub given: Tracked<IoRec<Input<Ctx>>>,
    /// Ghost: every output handed out since, in order.
    pub gave: Tracked<IoRec<Output<Ctx>>>,
}

/// The log only grows.
pub open spec fn log_grows<Ctx: Context>(a: Machine<Ctx>, b: Machine<Ctx>) -> bool { a.driver.log@@.is_prefix_of(b.driver.log@@) }

/// The machine has made one more call: this one.
pub open spec fn called<Ctx: Context>(a: Machine<Ctx>, k: Call<Ctx>, b: Machine<Ctx>) -> bool {
    &&& b.ok()
    &&& did::<Ctx>(a.driver, k, b.driver)
    &&& b.run@ == a.run@.then(k, b.driver)
}

/// The log only grows when an input is processed.
proof fn lemma_log_grows<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, b: Driver<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    requires processed::<Ctx>(a, m, b, r),
    ensures a.log@@.is_prefix_of(b.log@@),
{
}

impl<Ctx: Context> Machine<Ctx> {
    pub open spec fn ok(self) -> bool {
        &&& self.run@.ok()
        &&& self.run@.at.last() == self.driver
        &&& self.given@@ == inputs::<Ctx>(self.run@.calls)
        &&& self.gave@@ == outputs::<Ctx>(self.run@.calls)
    }

    /// No call was made yet.
    pub open spec fn fresh(self) -> bool { self.ok() && self.run@.calls.len() == 0 && self.given@@.len() == 0 && self.gave@@.len() == 0 }

    /// Consensus begins at its first height.
    pub fn new(ctx: Ctx, height: Ctx::Height, validator_set: Ctx::ValidatorSet, address: Ctx::Address, threshold_params: ThresholdParams,
        Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>) -> (r: Self)
        requires standard(threshold_params),
        ensures r.fresh(), begun::<Ctx>(r.driver, height, validator_set, address, proposer),
    {
        let driver = Driver::new(ctx, height, validator_set, address, threshold_params, Ghost(proposer));
        let ghost d = driver;
        let tracked given: IoRec<Input<Ctx>> = IoRec::new();
        let tracked gave: IoRec<Output<Ctx>> = IoRec::new();
        Machine { driver, run: Ghost(Run { at: seq![d], calls: Seq::empty() }), given: Tracked(given), gave: Tracked(gave) }
    }

    /// Another height begins: another instance of the protocol, with a run and records of its own.
    pub fn move_to_height(&mut self, height: Ctx::Height, validator_set: Ctx::ValidatorSet, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>)
        requires standard(old(self).driver.threshold_params),
        ensures self.fresh(), begun::<Ctx>(self.driver, height, validator_set, old(self).driver.address, proposer),
    {
        self.driver.move_to_height(height, validator_set, Ghost(proposer));
        let tracked given: IoRec<Input<Ctx>> = IoRec::new();
        let tracked gave: IoRec<Output<Ctx>> = IoRec::new();
        self.run = Ghost(Run { at: seq![self.driver], calls: Seq::empty() });
        self.given = Tracked(given);
        self.gave = Tracked(gave);
    }

    /// What every call does last: it is entered in the run.
    proof fn enter(a: Self, b: Self, k: Call<Ctx>)
        requires
            a.ok(), did::<Ctx>(a.driver, k, b.driver), b.run@ == a.run@.then(k, b.driver),
            b.given@@ == a.given@@ + input_of::<Ctx>(k), b.gave@@ == a.gave@@ + outputs_of::<Ctx>(k),
        ensures called::<Ctx>(a, k, b),
    {
        let (r0, r1) = (a.run@, b.run@);
        assert(r1.calls.drop_last() =~= r0.calls);
        assert(r1.at[0] == r0.at[0]);
        assert forall|x: int| 0 <= x < r1.calls.len() implies did::<Ctx>(r1.at[x], #[trigger] r1.calls[x], r1.at[x + 1]) by {
            if x < r0.calls.len() { assert(did::<Ctx>(r0.at[x], r0.calls[x], r0.at[x + 1])); }
        }
    }

    /// `Driver::process`.
    pub fn process(&mut self, msg: Input<Ctx>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
        requires old(self).ok(), host_ok::<Ctx>(old(self).driver, msg),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::Process(msg, r), *self),
            recvd_gains(old(self).given@@, self.given@@, seq![msg]),
            sent_gains(old(self).gave@@, self.gave@@, outputs_of::<Ctx>(Call::Process(msg, r))),
    {
        hide(Driver::wf);
        hide(host_ok);
        hide(processed);
        let ghost m = msg;
        proof { self.given.borrow_mut().cross(seq![m]); }
        let r = self.driver.process(msg);
        proof { lemma_log_grows::<Ctx>(old(self).driver, m, self.driver, r); }
        let ghost k = Call::<Ctx>::Process(m, r);
        proof { self.gave.borrow_mut().cross(outputs_of::<Ctx>(k)); }
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { Self::enter(*old(self), *self, k); }
        r
    }

    /// `votes_mut().detect_equivocation(vote)`.
    pub fn detect_vote_equivocation(&mut self, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
        requires old(self).ok(),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::CompareVote(vote, r), *self),
            recvd_same(old(self).given@@, self.given@@), sent_same(old(self).gave@@, self.gave@@),
    {
        let ghost v = vote;
        let r = self.driver.detect_vote_equivocation(vote);
        let ghost k = Call::<Ctx>::CompareVote(v, r);
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { self.lemma_silent(k); Self::enter(*old(self), *self, k); }
        r
    }

    /// `Driver::record_proposal_evidence`.
    pub fn record_proposal_evidence(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (r: bool)
        requires old(self).ok(),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::RecordProposals(existing, conflicting, r), *self),
            recvd_same(old(self).given@@, self.given@@), sent_same(old(self).gave@@, self.gave@@),
    {
        let ghost (x, y) = (existing, conflicting);
        let r = self.driver.record_proposal_evidence(existing, conflicting);
        let ghost k = Call::<Ctx>::RecordProposals(x, y, r);
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { self.lemma_silent(k); Self::enter(*old(self), *self, k); }
        r
    }

    /// `Driver::take_vote_evidence`.
    pub fn take_vote_evidence(&mut self) -> (r: VoteEvidenceMap<Ctx>)
        requires old(self).ok(),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::TakeVoteEvidence(r), *self),
            recvd_same(old(self).given@@, self.given@@), sent_same(old(self).gave@@, self.gave@@),
    {
        let r = self.driver.take_vote_evidence();
        let ghost k = Call::<Ctx>::TakeVoteEvidence(r);
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { self.lemma_silent(k); Self::enter(*old(self), *self, k); }
        r
    }

    /// `Driver::take_proposal_evidence`.
    pub fn take_proposal_evidence(&mut self) -> (r: ProposalEvidenceMap<Ctx>)
        requires old(self).ok(),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::TakeProposalEvidence(r), *self),
            recvd_same(old(self).given@@, self.given@@), sent_same(old(self).gave@@, self.gave@@),
    {
        let r = self.driver.take_proposal_evidence();
        let ghost k = Call::<Ctx>::TakeProposalEvidence(r);
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { self.lemma_silent(k); Self::enter(*old(self), *self, k); }
        r
    }

    /// A call about evidence neither takes an input nor hands an output out.
    proof fn lemma_silent(&self, k: Call<Ctx>)
        requires !(k is Process),
        ensures self.given@@ + input_of::<Ctx>(k) == self.given@@, self.gave@@ + outputs_of::<Ctx>(k) == self.gave@@,
    {
        assert(self.given@@ + input_of::<Ctx>(k) =~= self.given@@);
        assert(self.gave@@ + outputs_of::<Ctx>(k) =~= self.gave@@);
    }
}

} // verus!
