// The lost lock on unmodified v0.6.0-rc.3: `apply_input` takes the round state out, `get_proposer()?` leaves, and the state is
// gone. Fixed upstream before the pin (core-driver/src/driver.rs, `with_round_state`); ../recovery.rs has the same calls there.
#[path = "../host.rs"]
mod host;
use host::{say::*, *};
use malachitebft_core_driver::{Driver, Error, Input, Output, ThresholdParams};
use malachitebft_core_types::VoteType::{Precommit, Prevote};

/// The votes a driver casts, as (kind, round, id).
fn votes(o: Vec<Output<Ctx>>) -> Vec<(VoteType, Round, NilOrVal<u64>)> {
    o.into_iter().filter_map(|o| if let Output::Vote(v) = o { Some((v.typ, v.round, v.value)) } else { None }).collect()
}
fn main() {
    let (r0, r1) = (Round::new(0), Round::new(1));
    let mut d = Driver::new(Ctx, H, four(), N(2), ThresholdParams::default());
    // Round 0: the value 7 gets a polka, so validator 2 locks it and precommits it.
    d.process(Input::NewRound(H, r0, N(1))).unwrap();
    d.process(Input::Proposal(proposal(1, 0, 7, Round::Nil), Validity::Valid)).unwrap();
    let mut cast = vec![];
    for i in 1..=3 { cast.extend(votes(d.process(Input::Vote(vote(i, Prevote, 0, Some(7)))).unwrap())); }
    assert_eq!(cast, [(Precommit, r0, NilOrVal::Val(7))]);
    assert_eq!(d.round_state().locked.as_ref().map(|l| (l.value.id, l.round)), Some((7, r0)));

    // Round 1 with a proposer who is no validator: an error, and the lock, the valid value and the height are gone.
    assert_eq!(d.process(Input::NewRound(H, r1, N(9))), Err(Error::ProposerNotFound(N(9))));
    assert_eq!((d.round_state().locked.clone(), d.valid_value().cloned(), d.height()), (None, None, N(0)));

    // The call is made again with a validator. Now 2 prevotes and precommits another value, with no proof of a later polka.
    d.process(Input::NewRound(H, r1, N(3))).unwrap();
    let mut cast = votes(d.process(Input::Proposal(proposal(3, 1, 8, Round::Nil), Validity::Valid)).unwrap());
    for i in [2, 3, 4] { cast.extend(votes(d.process(Input::Vote(vote(i, Prevote, 1, Some(8)))).unwrap())); }
    assert_eq!(cast, [(Prevote, r1, NilOrVal::Val(8)), (Precommit, r1, NilOrVal::Val(8))]);
    println!("v0.6.0-rc.3 loses the lock: precommit 7 in round 0, an error, prevote and precommit 8 in round 1");
}
