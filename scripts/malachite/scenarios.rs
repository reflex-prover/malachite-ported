//! All inputs shared by the upstream regression test and the differential test.
//! Only the adapter differs. Read-only assertions inspect the upstream driver.
//! The paired adapter compares every return and both driver views before returning.
use crate::host::{say::*, *};
use crate::trial;
use std::sync::atomic::{AtomicUsize, Ordering};
use malachitebft_core_driver::{Driver, Error, Input, Output};
use malachitebft_core_state_machine::state::{State, Step};
use malachitebft_core_types::VoteType::{Precommit, Prevote};
use malachitebft_core_types::{self as ut, ThresholdParam, Timeout, TimeoutKind};

// The scenarios run serially. Count only completed calls.
static COMPLETED: AtomicUsize = AtomicUsize::new(0);
struct D(trial::Subject);
impl std::ops::Deref for D {
    type Target = Driver<Ctx>;
    fn deref(&self) -> &Self::Target { trial::view(&self.0) }
}
impl D {
    fn process(&mut self, i: Input<Ctx>) -> Result<Vec<Output<Ctx>>, Error<Ctx>> {
        let result = trial::process(&mut self.0, i);
        COMPLETED.fetch_add(1, Ordering::Relaxed);
        result
    }
}

fn r(n: u32) -> Round { Round::new(n) }
fn new(me: u64) -> D { D(trial::new(N(me))) }
/// Validator 2 in round 0, whose proposer is 1.
fn started() -> D { let mut d = new(2); go(&mut d, Input::NewRound(H, r(0), N(1))); d }
fn go(d: &mut D, i: Input<Ctx>) -> Vec<String> {
    d.process(i).unwrap().into_iter().map(|o| match o {
        Output::Vote(v) => format!("{:?} {} {:?}", v.typ, v.round, v.value),
        Output::Decide(r, p) => format!("Decide {r} {}", p.value.id),
        Output::NewRound(_, r) => format!("NewRound {r}"),
        Output::ScheduleTimeout(t) => format!("{:?} {}", t.kind, t.round),
        Output::GetValue(_, r, _) => format!("GetValue {r}"),
        Output::Propose(p) => format!("Propose {} {} {}", p.round, p.value.id, p.pol),
    }).collect()
}
/// An error that changes nothing.
fn refused(d: &mut D, i: Input<Ctx>, e: Error<Ctx>) {
    let before = format!("{:?}", &**d);
    assert_eq!(d.process(i), Err(e));
    assert_eq!(format!("{:?}", &**d), before);
}
fn say(d: &mut D, from: u64, t: VoteType, n: u32, v: Option<u64>) -> Vec<String> { go(d, Input::Vote(vote(from, t, n, v))) }
fn hear(d: &mut D, from: u64, n: u32, v: u64, pol: Round, ok: Validity) -> Vec<String> { go(d, Input::Proposal(proposal(from, n, v, pol), ok)) }
fn ring(d: &mut D, k: TimeoutKind, n: u32) -> Vec<String> { go(d, Input::TimeoutElapsed(Timeout::new(r(n), k))) }
fn locked(s: &State<Ctx>) -> [Option<(u64, Round)>; 2] { [&s.locked, &s.valid].map(|v| v.as_ref().map(|v| (v.value.id, v.round))) }
/// Validator 2 has locked 7 in round 0.
fn with_lock() -> D {
    let mut d = started();
    assert_eq!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid), ["Prevote 0 Val(7)"]);
    assert!(say(&mut d, 1, Prevote, 0, Some(7)).is_empty() && say(&mut d, 2, Prevote, 0, Some(7)).is_empty());
    assert_eq!(say(&mut d, 3, Prevote, 0, Some(7)), ["Precommit 0 Val(7)"]);
    assert_eq!(locked(d.round_state()), [Some((7, r(0))); 2]);
    d
}
fn commit(n: u32, v: u64, who: &[u64]) -> ut::ExtendedCommitCertificate<Ctx> {
    ut::ExtendedCommitCertificate { height: H, round: r(n), value_id: v, commit_signatures: who.iter().map(|i| ut::ExtendedCommitSignature { address: N(*i), signature: *i, extension: None }).collect() }
}
fn polka(n: u32, v: u64, who: &[u64]) -> ut::PolkaCertificate<Ctx> {
    ut::PolkaCertificate { height: H, round: r(n), value_id: v, polka_signatures: who.iter().map(|i| ut::PolkaSignature { address: N(*i), signature: *i }).collect() }
}

fn r1_no_such_proposer() {
    // Start each reply from the same prefix. The follower received only a
    // timer, so replay is still in Propose at 0 with no GetValue outstanding.
    // The reply at 1 meets host_ok. The one at 0 is a runtime probe only.
    for reply in [1, 0] {
        let mut d = new(2);
        assert_eq!(go(&mut d, Input::NewRound(H, r(0), N(1))), ["Propose 0"]);
        assert_eq!((d.step(), d.round()), (Step::Propose, r(0)));
        assert_eq!(d.process(Input::NewRound(H, r(1), N(9))), Err(Error::ProposerNotFound(N(9))));
        assert_eq!((d.step(), d.round(), d.proposer_address()), (Step::Propose, r(1), Some(&N(9))));
        refused(&mut d, Input::ProposeValue(r(reply), val(7)), Error::ProposerNotFound(N(9)));
    }
    println!("Follower after proposer error passed both reply probes (1 in scope, 0 outside host_ok)");

    // driver.rs:246-256, 777: the lock, the valid value and the step stay; the call can be made again
    let mut d = with_lock();
    let old = d.round_state().clone();
    assert_eq!(d.process(Input::NewRound(H, r(1), N(9))), Err(Error::ProposerNotFound(N(9))));
    assert_eq!(*d.round_state(), State { round: r(1), ..old });
    d = with_lock();
    say(&mut d, 1, Precommit, 0, None);
    say(&mut d, 3, Precommit, 0, None);
    say(&mut d, 2, Precommit, 0, Some(7));
    assert_eq!(ring(&mut d, TimeoutKind::Precommit, 0), ["NewRound 1"]);
    assert_eq!(d.process(Input::NewRound(H, r(1), N(9))), Err(Error::ProposerNotFound(N(9))));
    assert_eq!(go(&mut d, Input::NewRound(H, r(1), N(3))), ["Propose 1"]);
    assert_eq!(locked(d.round_state()), [Some((7, r(0))); 2]);
    // another value without a proof is refused by the lock
    assert_eq!(hear(&mut d, 3, 1, 8, Round::Nil, Validity::Valid), ["Prevote 1 Nil"]);
}
fn r2_before_the_first_round() {
    // driver.rs:254, mux.rs:94: votes and proposals wait; what would move the state machine is an error
    let mut d = new(2);
    assert!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid).is_empty());
    refused(&mut d, Input::TimeoutElapsed(Timeout::new(r(0), TimeoutKind::Propose)), Error::NoProposer(H, Round::Nil));
    assert_eq!(go(&mut d, Input::NewRound(H, r(0), N(1))), ["Propose 0", "Prevote 0 Val(7)"]);
    let mut d = new(2);
    assert!(say(&mut d, 1, Prevote, 0, Some(7)).is_empty());
    assert_eq!(d.votes().per_round(r(0)).unwrap().received_votes().len(), 1);
    // all that a decision in round 0 takes: a start of round 0 finds it, a start of round 1 does not, until the certificate comes again
    for n in [0, 1] {
        let mut d = new(2);
        assert!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid).is_empty());
        assert_eq!(d.process(Input::CommitCertificate(commit(0, 7, &[1, 3, 4]))), Err(Error::NoProposer(H, Round::Nil)));
        let out = go(&mut d, Input::NewRound(H, r(n), N(n as u64 + 1)));
        if n == 0 { assert_eq!(out, ["Propose 0", "Decide 0 7"]); continue; }
        assert_eq!(out, ["Propose 1", "GetValue 1"]);
        assert!(say(&mut d, 2, Precommit, 0, Some(7)).is_empty() && d.decided_value().is_none());
        go(&mut d, Input::CommitCertificate(commit(0, 7, &[1, 3, 4])));
        assert_eq!(d.decided_value().map(|v| v.1.id), Some(7));
    }
}
fn r3_another_height() {
    // driver.rs:445, 470, 521, 540
    let mut d = with_lock();
    let other = N(5);
    let (mut p, mut v, mut c, mut q) = (proposal(1, 0, 7, Round::Nil), vote(1, Prevote, 0, None), commit(0, 7, &[1, 2, 3]), polka(0, 7, &[1, 2, 3]));
    (p.message.height, v.message.height, c.height, q.height) = (other, other, other, other);
    refused(&mut d, Input::Proposal(p, Validity::Valid), Error::InvalidProposalHeight { proposal_height: other, consensus_height: H });
    refused(&mut d, Input::Vote(v), Error::InvalidVoteHeight { vote_height: other, consensus_height: H });
    refused(&mut d, Input::CommitCertificate(c), Error::InvalidCertificateHeight { certificate_height: other, consensus_height: H });
    refused(&mut d, Input::PolkaCertificate(q), Error::InvalidCertificateHeight { certificate_height: other, consensus_height: H });
}
fn r4_votes_that_do_not_count() {
    // driver.rs:551; keeper.rs:135, 141, 377, 398: a stranger, a copy, a second vote
    let mut d = started();
    refused(&mut d, Input::Vote(vote(9, Prevote, 0, None)), Error::ValidatorNotFound(N(9)));
    for _ in 0..5 { assert!(say(&mut d, 1, Prevote, 0, Some(7)).is_empty()); }
    assert!(say(&mut d, 1, Prevote, 0, Some(8)).is_empty());
    assert_eq!(d.votes().per_round(r(0)).unwrap().received_votes().len(), 1);
    assert_eq!(d.votes().evidence().get(&N(1)).map(|e| e.len()), Some(1));
    // the first vote stands: 7 still needs two more
    say(&mut d, 3, Prevote, 0, Some(8));
    say(&mut d, 4, Prevote, 0, Some(8));
    assert!(!d.votes().is_threshold_met(&r(0), Prevote, ut::Threshold::Value(8)));
    for id in [8, 9, 10, 11] { assert!(say(&mut d, 1, Prevote, 0, Some(id)).is_empty()); }
    assert_eq!(d.votes().evidence().get(&N(1)).map(|e| e.len()), Some(3));
    // The same vote inside a certificate can replace the first vote even at the evidence cap.
    go(&mut d, Input::PolkaCertificate(polka(0, 8, &[1, 3, 4])));
    assert!(d.votes().is_threshold_met(&r(0), Prevote, ut::Threshold::Value(8)));
    assert_eq!(d.votes().evidence().get(&N(1)).map(|e| e.len()), Some(3));
}
fn r5_two_proposals() {
    // proposal_keeper.rs:122-160: both are kept with evidence; one prevote is cast
    let mut d = started();
    assert_eq!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid), ["Prevote 0 Val(7)"]);
    assert!(hear(&mut d, 1, 0, 8, Round::Nil, Validity::Valid).is_empty());
    assert_eq!((d.proposals_and_validities_for_round(r(0)).len(), d.proposals().evidence().len()), (2, 1));
}
fn r6_an_invalid_value() {
    // A fresh invalid proposal triggers a nil prevote. A polka for it can start the prevote timer.
    let mut d = started();
    assert_eq!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Invalid), ["Prevote 0 Nil"]);
    for i in [1, 3] { assert!(say(&mut d, i, Prevote, 0, Some(7)).is_empty()); }
    assert_eq!(say(&mut d, 4, Prevote, 0, Some(7)), ["Prevote 0"]);
    assert_eq!(locked(d.round_state()), [None; 2]);
    // with a pol_round whose polka is not here it waits
    let mut d = started();
    for k in [TimeoutKind::Propose, TimeoutKind::Prevote, TimeoutKind::Precommit] { ring(&mut d, k, 0); }
    go(&mut d, Input::NewRound(H, r(1), N(1)));
    assert!(hear(&mut d, 1, 1, 7, r(0), Validity::Invalid).is_empty() && hear(&mut d, 1, 1, 8, r(0), Validity::Valid).is_empty());
    assert_eq!(ring(&mut d, TimeoutKind::Propose, 1), ["Prevote 1 Nil"]);
}
fn r7_a_certificate_without_its_value() {
    // A commit and a polka without proposals have different effects.
    let mut d = started();
    refused(&mut d, Input::SyncDecision(proposal(1, 0, 7, Round::Nil).message), Error::CertificateNotFound { round: r(0), value_id: 7 });
    assert_eq!(go(&mut d, Input::CommitCertificate(commit(0, 7, &[1, 3, 4]))), ["Precommit 0"]);
    assert_eq!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid), ["Decide 0 7"]);
    let mut d = started();
    assert_eq!(go(&mut d, Input::CommitCertificate(commit(2, 7, &[1, 3, 4]))), ["NewRound 2"]);
    assert_eq!(d.round_certificate().map(|c| c.enter_round), Some(r(2)));
    assert_eq!(go(&mut d, Input::NewRound(H, r(2), N(3))), ["Propose 2", "Precommit 2"]);
    assert_eq!(go(&mut d, Input::SyncDecision(proposal(3, 2, 7, Round::Nil).message)), ["Decide 2 7"]);
    let mut d = started();
    assert_eq!(go(&mut d, Input::PolkaCertificate(polka(0, 7, &[1, 3, 4]))), Vec::<String>::new());
    assert_eq!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid), ["Prevote 0 Val(7)", "Precommit 0 Val(7)"]);
    let mut d = started();
    assert_eq!(go(&mut d, Input::PolkaCertificate(polka(2, 7, &[1, 3, 4]))), ["NewRound 2"]);
}
fn r8_skipped_rounds() {
    // keeper.rs:415-440, driver.rs:575-590: more than a third ahead; the lock goes along
    let mut d = with_lock();
    assert!(say(&mut d, 3, Prevote, 4, None).is_empty());
    assert_eq!(say(&mut d, 4, Precommit, 4, None), ["NewRound 4"]);
    assert_eq!(d.round_certificate().map(|c| (c.enter_round, c.certificate.round_signatures.len())), Some((r(4), 2)));
    assert_eq!(go(&mut d, Input::NewRound(H, r(4), N(1))), ["Propose 4"]);
    assert_eq!(locked(d.round_state()), [Some((7, r(0))); 2]);
    assert_eq!(hear(&mut d, 1, 4, 8, Round::Nil, Validity::Valid), ["Prevote 4 Nil"]);
}
fn r9_timers() {
    // Only Propose and Prevote require the matching step. Precommit is effective
    // even with no such timer scheduled, as long as the current step is not Commit.
    let mut early = started();
    assert_eq!(early.step(), Step::Propose);
    assert_eq!(format!("{:?}", early.round_state().scheduled_timeouts), "ScheduledTimeouts { bits: 1 }");
    assert_eq!(ring(&mut early, TimeoutKind::Precommit, 0), ["NewRound 1"]);
    assert_eq!((early.step(), early.round()), (Step::Unstarted, r(1)));
    assert_eq!(early.round_state().scheduled_timeouts, Default::default());
    assert_eq!(ring(&mut early, TimeoutKind::Precommit, 1), ["NewRound 2"]);
    // A precommit timer set between announcement and start is reset on start.
    let mut waiting = started();
    ring(&mut waiting, TimeoutKind::Precommit, 0);
    for i in [1, 3] { assert!(say(&mut waiting, i, Precommit, 1, None).is_empty()); }
    assert_eq!(say(&mut waiting, 4, Precommit, 1, None), ["Precommit 1"]);
    assert_eq!(waiting.step(), Step::Unstarted);
    assert_eq!(go(&mut waiting, Input::NewRound(H, r(1), N(1))), ["Propose 1", "Precommit 1"]);
    let mut prevoting = started();
    assert_eq!(ring(&mut prevoting, TimeoutKind::Propose, 0), ["Prevote 0 Nil"]);
    assert_eq!(ring(&mut prevoting, TimeoutKind::Precommit, 0), ["NewRound 1"]);
    // Host-only timers, mismatched rounds and step-specific timeouts.
    let mut d = started();
    for k in [TimeoutKind::Rebroadcast, TimeoutKind::FinalizeHeight(std::time::Duration::ZERO), TimeoutKind::Prevote] { assert!(ring(&mut d, k, 0).is_empty()); }
    for k in [TimeoutKind::Propose, TimeoutKind::Prevote, TimeoutKind::Precommit] {
        assert!(ring(&mut d, k, 3).is_empty());
    }
    assert_eq!(ring(&mut d, TimeoutKind::Propose, 0), ["Prevote 0 Nil"]);
    assert!(ring(&mut d, TimeoutKind::Propose, 0).is_empty());
    assert_eq!(ring(&mut d, TimeoutKind::Prevote, 0), ["Precommit 0 Nil"]);
    assert_eq!(ring(&mut d, TimeoutKind::Precommit, 0), ["NewRound 1"]);
}
fn r10_a_round_begun_again() {
    // driver.rs:389-424: the machine may vote again, the driver sends nothing that differs from its last vote
    let mut d = started();
    assert_eq!(ring(&mut d, TimeoutKind::Propose, 0), ["Prevote 0 Nil"]);
    assert_eq!(ring(&mut d, TimeoutKind::Prevote, 0), ["Precommit 0 Nil"]);
    assert_eq!(ring(&mut d, TimeoutKind::Precommit, 0), ["NewRound 1"]);
    go(&mut d, Input::NewRound(H, r(0), N(1)));
    assert!(hear(&mut d, 1, 0, 7, Round::Nil, Validity::Valid).is_empty());
    assert_eq!(d.last_prevote().map(|v| v.value.clone()), Some(NilOrVal::Nil));
}
fn r11_after_the_decision() {
    // state_machine.rs:214
    let mut d = with_lock();
    for i in [1, 3] { say(&mut d, i, Precommit, 0, Some(7)); }
    assert_eq!(say(&mut d, 4, Precommit, 0, Some(7)), ["Decide 0 7"]);
    let end = d.round_state().clone();
    assert_eq!((end.step, d.decided_value().map(|v| v.1.id)), (Step::Commit, Some(7)));
    assert_eq!(d.proposals_and_validities_for_round(r(0)).len(), 1);
    assert!(hear(&mut d, 1, 0, 8, Round::Nil, Validity::Valid).is_empty());
    assert_eq!(d.proposals_and_validities_for_round(r(0)).len(), 2);
    assert_eq!(d.proposals().evidence().len(), 1);
    // State::eq deliberately omits scheduled_timeouts.
    assert_eq!(*d.round_state(), end);
    assert_eq!(d.round_state().scheduled_timeouts, end.scheduled_timeouts);
    assert!(d.commit_certificate(r(0), &7).is_none());
    for i in [Input::CommitCertificate(commit(0, 7, &[1, 3, 4])), Input::Vote(vote(2, Precommit, 0, Some(7))),
        Input::ProposeValue(r(0), val(8)), Input::TimeoutElapsed(Timeout::new(r(0), TimeoutKind::Precommit)), Input::PolkaCertificate(polka(0, 7, &[1, 3, 4]))] {
        assert!(go(&mut d, i).is_empty());
        assert_eq!(*d.round_state(), end);
        assert_eq!(d.round_state().scheduled_timeouts, end.scheduled_timeouts);
    }
    assert!(d.commit_certificate(r(0), &7).is_some());
    assert!(d.votes().has_vote(&vote(2, Precommit, 0, Some(7))));
}
fn r12_an_answer_that_is_late() {
    // state_machine.rs:246: a value for a step or a round that is over; a value of an earlier polka is proposed again unasked
    let mut d = new(1);
    assert_eq!(go(&mut d, Input::NewRound(H, r(0), N(1))), ["Propose 0", "GetValue 0"]);
    ring(&mut d, TimeoutKind::Propose, 0);
    assert!(go(&mut d, Input::ProposeValue(r(0), val(7))).is_empty());
    let mut d = with_lock();
    say(&mut d, 3, Prevote, 1, None);
    assert_eq!(say(&mut d, 4, Prevote, 1, None), ["NewRound 1"]);
    assert_eq!(go(&mut d, Input::NewRound(H, r(1), N(2))), ["Propose 1 7 0"]);
}
fn r13_the_limits_of_the_thresholds() {
    // threshold.rs:71-77, 83-104
    let (q, f) = (ThresholdParam::TWO_F_PLUS_ONE, ThresholdParam::F_PLUS_ONE);
    for t in [1u64, 2, 3, 4, 7, 100, u64::MAX - 2, u64::MAX - 1, u64::MAX] {
        for (p, n) in [(q, 2u128), (f, 1)] {
            let least = (t as u128 * n / 3 + 1) as u64;
            assert!(p.is_met(least, t) && !p.is_met(least - 1, t));
            assert_eq!(p.min_expected(t), least);
            let observed = (p.min_expected(t), p.is_met(least - 1, t), p.is_met(least, t));
            assert_eq!(trial::threshold(n as u64, t, least), observed);
            COMPLETED.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// What host-contract.md asks of an application's votes and proposals, on samples, read through upstream's own traits.
fn the_applications_laws() {
    use ut::{Context as _, Proposal as _, SignedExtension, SignedMessage, Vote as _};
    // Signed extensions of which two differ in the payload only and two in the signature only.
    let exts: [SignedExtension<Ctx>; 3] = [(1, 10), (2, 10), (1, 20)].map(|(n, sig)| SignedMessage::new(Ext(n), sig));
    let what = |v: &Vote| (v.vote_type(), v.height(), v.round(), v.value().clone(), *v.validator_address());
    // `extend` sets the extension, payload and signature, and nothing else. A copy keeps it.
    let extended = |v: &Vote, e: &SignedExtension<Ctx>| {
        let one = v.clone().extend(e.clone());
        assert_eq!(what(&one), what(v));
        assert_eq!((one.extension(), one.clone().extension()), (Some(e), Some(e)));
        one
    };
    let rounds = [Round::Nil, r(0), r(1)];
    let mut places = vec![];
    for h in [N(1), N(2)] { for r in rounds { for a in [N(3), N(4)] { places.push((h, r, a)); } } }
    let mut votes = vec![];
    for &(h, r, a) in &places {
        for v in [NilOrVal::Nil, NilOrVal::Val(7), NilOrVal::Val(8)] {
            for (new, typ) in [(Ctx.new_prevote(h, r, v.clone(), a), Prevote), (Ctx.new_precommit(h, r, v.clone(), a), Precommit)] {
                // The constructor sets what it is given and its kind, and no extension.
                assert_eq!(what(&new), (typ, h, r, v.clone(), a));
                assert!(new.extension().is_none(), "a new vote has an extension");
                // Each extension on a vote without one, then each in place of it.
                for e in &exts {
                    let one = extended(&new, e);
                    votes.extend(exts.iter().map(|f| extended(&one, f)));
                    votes.push(one);
                }
                votes.push(new);
            }
        }
    }
    // Votes are equal if all but the extension is. Signed ones have the same signature too.
    for v in &votes { for w in &votes { assert_eq!(v == w, what(v) == what(w)); } }
    assert!(SignedMessage::<Ctx, _>::new(votes[0].clone(), 1) != SignedMessage::new(votes[0].clone(), 2));
    // Proposals are equal if and only if height, round, whole value, POL round and proposer are.
    let what = |p: &Proposal| (p.height(), p.round(), p.value().clone(), p.pol_round(), *p.validator_address());
    let mut proposals = vec![];
    for &(h, r, a) in &places {
        for v in [val(7), val(8), Val { id: 7, body: 1 }] {
            for pol in rounds {
                let new = Ctx.new_proposal(h, r, v.clone(), pol, a);
                assert_eq!(what(&new), (h, r, v.clone(), pol, a));
                assert_eq!(what(&new.clone()), what(&new));
                proposals.push(new);
            }
        }
    }
    for p in &proposals { for q in &proposals { assert_eq!(p == q, what(p) == what(q)); } }
    // The keys of upstream's maps: `cmp` says `Equal` if and only if `==` does.
    for a in 0..10u64 { for b in 0..10 {
        assert_eq!(N(a).cmp(&N(b)).is_eq(), N(a) == N(b));
        let id = |n| ut::Value::id(&val(n));
        assert_eq!(id(a).cmp(&id(b)).is_eq(), id(a) == id(b));
    } }
    println!("The application of the tests keeps the laws of the host contract ({} votes and {} proposals compared)", votes.len(), proposals.len());
}

pub fn run() {
    the_applications_laws();
    let all: [(&str, fn()); 13] = [("R1 a proposer who is no validator", r1_no_such_proposer), ("R2 input before the first round", r2_before_the_first_round), ("R3 input of another height", r3_another_height),
        ("R4 votes that do not count", r4_votes_that_do_not_count), ("R5 two proposals", r5_two_proposals), ("R6 an invalid value", r6_an_invalid_value), ("R7 a certificate without its value", r7_a_certificate_without_its_value),
        ("R8 skipped rounds", r8_skipped_rounds), ("R9 timers", r9_timers), ("R10 a round begun again", r10_a_round_begun_again), ("R11 after the decision", r11_after_the_decision),
        ("R12 an answer that is late", r12_an_answer_that_is_late), ("R13 the limits of the thresholds", r13_the_limits_of_the_thresholds)];
    for (index, (name, f)) in all.into_iter().enumerate() {
        assert!(name.starts_with(&format!("R{} ", index + 1)));
        COMPLETED.store(0, Ordering::Relaxed);
        f();
        let n = COMPLETED.load(Ordering::Relaxed);
        assert!(n > 0, "{name} was not exercised");
        println!("{name} ({n} completed {})", if index == 12 { "threshold cases" } else { "process calls" });
    }
}
