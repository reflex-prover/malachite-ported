//! F2 and F3 of findings.md on the unmodified pin, by calls of the driver. No code of the port is used. recovery.sh runs this twice,
//! without debug assertions, as in upstream's release builds (argument `release`), and with them (`debug`). Both runs must end as
//! asserted here. handler/verdicts.rs shows F2 through core-consensus.
mod host;
use host::{say::*, *};
use malachitebft_core_driver::{Driver, Input, ThresholdParams};
use malachitebft_core_types::{self as ut, VoteType::{Precommit, Prevote}};
use std::panic::{catch_unwind, set_hook, take_hook, AssertUnwindSafe};
use std::sync::Mutex;
use Validity::{Invalid, Valid};

fn started(set: Set) -> Driver<Ctx> {
    let mut d = Driver::new(Ctx, H, set, N(2), ThresholdParams::default());
    d.process(Input::NewRound(H, Round::new(0), N(1))).unwrap();
    d
}

// ---- F2: core-driver/src/proposal_keeper.rs:164-179 ----

/// Validator 1, the proposer of round 0, proposes `v`, and the application gives this verdict.
fn hear(d: &mut Driver<Ctx>, v: u64, ok: Validity) { d.process(Input::Proposal(proposal(1, 0, v, Round::Nil), ok)).unwrap(); }
/// The evidence against validator 1, as ids. Two proposals with one id are the same message here.
fn pairs(d: &Driver<Ctx>) -> Vec<(u64, u64)> {
    d.proposals().evidence().get(&N(1)).into_iter().flatten().map(|(a, b)| {
        assert_eq!(a.message.value.id == b.message.value.id, a.message == b.message);
        (a.message.value.id, b.message.value.id)
    }).collect()
}
fn f2_evidence_of_one_proposal_twice() {
    // The verdict on the first proposal changes, in either direction, after a second proposal came.
    for (first, then) in [(Invalid, Valid), (Valid, Invalid)] {
        let mut d = started(four());
        hear(&mut d, 7, first);
        assert_eq!(pairs(&d), []);
        hear(&mut d, 8, Valid);
        assert_eq!(pairs(&d), [(7, 8)]);
        hear(&mut d, 7, then);
        assert_eq!(pairs(&d), [(7, 8), (7, 7)]);
        // It takes one of the three places. Of two more pairs that do prove a breach, one finds room.
        hear(&mut d, 9, Valid);
        hear(&mut d, 10, Valid);
        assert_eq!(pairs(&d), [(7, 8), (7, 7), (7, 9)]);
    }
    // Without a change of verdict on the first proposal there is no such pair.
    let mut d = started(four());
    for (v, ok) in [(7, Valid), (8, Invalid), (7, Valid), (8, Valid)] { hear(&mut d, v, ok); }
    assert_eq!(pairs(&d), [(7, 8)]);
    // If the host took the evidence in between, the pair is there alone.
    let mut d = started(four());
    hear(&mut d, 7, Invalid);
    hear(&mut d, 8, Valid);
    assert_eq!(d.take_proposal_evidence().get(&N(1)).map(Vec::len), Some(1));
    hear(&mut d, 7, Valid);
    assert_eq!(pairs(&d), [(7, 7)]);
    println!("F2 on the pin: evidence made of one proposal twice, in one of the three places");
}

// ---- F3: core-votekeeper/src/value_weights.rs:42-45 ----

/// Four validators of power 1, and 5 and 6 of power 0.
fn with_powerless() -> Set {
    let mut set = four();
    set.0.extend([5, 6].map(|i| Validator { address: N(i), power: 0 }));
    set
}
/// `voters` vote nil in a new driver, then certificates for 7 arrive, each with these signers in this order: how the last call ends.
fn replaced(typ: VoteType, voters: &[u64], certificates: &[&[u64]]) -> Result<Driver<Ctx>, (String, u32, String)> {
    static SEEN: Mutex<Option<(String, u32, String)>> = Mutex::new(None);
    let mut d = started(with_powerless());
    for i in voters { d.process(Input::Vote(vote(*i, typ, 0, None))).unwrap(); }
    let (round, value_id) = (Round::new(0), 7);
    let certificate = |signers: &[u64]| match typ {
        Prevote => Input::PolkaCertificate(ut::PolkaCertificate { height: H, round, value_id,
            polka_signatures: signers.iter().map(|i| ut::PolkaSignature { address: N(*i), signature: *i }).collect() }),
        Precommit => Input::CommitCertificate(ut::ExtendedCommitCertificate { height: H, round, value_id,
            commit_signatures: signers.iter().map(|i| ut::ExtendedCommitSignature { address: N(*i), signature: *i, extension: None }).collect() }),
    };
    let (last, earlier) = certificates.split_last().unwrap();
    for signers in earlier { d.process(certificate(signers)).unwrap(); }
    let hook = take_hook();
    set_hook(Box::new(|p| {
        let at = p.location().unwrap();
        let said = p.payload().downcast_ref::<&str>().map(|s| s.to_string()).or(p.payload().downcast_ref::<String>().cloned());
        *SEEN.lock().unwrap() = Some((at.file().to_string(), at.line(), said.unwrap_or_default()));
    }));
    let end = catch_unwind(AssertUnwindSafe(|| d.process(certificate(last)).map(|_| ())));
    set_hook(hook);
    match end {
        Ok(r) => { r.unwrap(); Ok(d) }
        Err(_) => Err(SEEN.lock().unwrap().take().unwrap()),
    }
}
fn f3_a_vote_of_no_weight_is_replaced(asserts: bool) {
    // The replaced vote before took the entry of nil away: that of a validator of power 0, or the last one with power. It was
    // replaced by the same certificate or by an earlier one.
    for typ in [Prevote, Precommit] {
        let cases: [(&[u64], &[&[u64]]); 4] = [
            (&[5, 6], &[&[1, 2, 3, 4, 5, 6]]), (&[4, 5], &[&[1, 2, 3, 4, 5]]),
            (&[5, 6], &[&[1, 2, 3, 4, 5], &[1, 2, 3, 4, 6]]), (&[4, 5], &[&[1, 2, 3, 4], &[1, 2, 3, 5]]),
        ];
        for (voters, certificates) in cases {
            match replaced(typ, voters, certificates) {
                Err((file, line, said)) => {
                    assert!(asserts, "{file}:{line}: {said}");
                    assert!(file.ends_with("core-votekeeper/src/value_weights.rs"), "{file}");
                    assert_eq!((line, said.as_str()), (43, "sub called on a value with no tallied weight"));
                }
                Ok(d) => {
                    assert!(!asserts, "no panic with debug assertions");
                    // The certificate counts in full, and nothing is left behind nil.
                    let votes = d.votes().per_round(Round::new(0)).unwrap().votes();
                    assert_eq!((votes.get_weight(typ, &NilOrVal::Val(7)), votes.get_weight(typ, &NilOrVal::Nil), votes.weight_sum(typ)), (4, 0, 4));
                }
            }
        }
        // With the entry still there the same vote does no harm in any build: in a new driver and one certificate, a validator of
        // power 0 whose vote is the only one replaced, or is replaced before the last weight behind nil.
        for (voters, signers) in [(&[5][..], &[1, 2, 3, 4, 5][..]), (&[4, 5], &[5, 1, 2, 3, 4])] {
            assert!(replaced(typ, voters, &[signers]).is_ok());
        }
    }
    println!("F3 on the pin: {}", if asserts { "the debug assertion at value_weights.rs:43 panics, within one certificate and across two" } else { "no panic without debug assertions, and the tally is right" });
}

fn main() {
    let asserts = match std::env::args().nth(1).as_deref() { Some("release") => false, Some("debug") => true, x => panic!("release or debug, not {x:?}") };
    assert_eq!(cfg!(debug_assertions), asserts, "built with the other profile");
    f2_evidence_of_one_proposal_twice();
    f3_a_vote_of_no_weight_is_replaced(asserts);
}
