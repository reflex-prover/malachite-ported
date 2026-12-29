//! F2 of findings.md through `core-consensus` at the unmodified pin: which changes of the application's verdict its input handler
//! passes on to the driver. Signatures count as good and WAL writes as done. No code of the port is used.
#[path = "../host.rs"]
mod host;
use host::{say::*, *};
use malachitebft_core_consensus::{process, Effect, Error, Input, Params, ProposedValue, Resumable, State, ValuePayload};
use malachitebft_core_types::{ValueOrigin, VoteExtensionPolicy};
use Validity::{Invalid, Valid};

fn give(s: &mut State<Ctx>, input: Input<Ctx>) {
    let end: Result<(), Error<Ctx>> = process!(input: input, state: s, metrics: &(), with: effect => match effect {
        Effect::VerifySignature(_, _, r) => Ok::<_, ()>(r.resume_with(true)),
        Effect::CancelAllTimeouts(r) | Effect::ScheduleTimeout(_, r) | Effect::StartRound(_, _, _, _, _, r) | Effect::WalAppend(_, _, r) => Ok(r.resume_with(())),
        x => panic!("unexpected effect {x:?}"),
    });
    end.unwrap();
}
/// The application's verdict on value `id`, which it names as a value of round `r`.
fn verdict(s: &mut State<Ctx>, r: u32, id: u64, validity: Validity) {
    let value = ProposedValue { height: H, round: Round::new(r), valid_round: Round::Nil, proposer: N(1 + r as u64), value: val(id), validity };
    give(s, Input::ProposedValue(value, ValueOrigin::Consensus));
}
/// The evidence against validator 2, as ids, and the verdict that the driver holds for its first proposal.
fn held(s: &State<Ctx>) -> (Vec<(u64, u64)>, Validity) {
    let pairs = s.driver.proposals().evidence().get(&N(2)).into_iter().flatten().map(|(a, b)| (a.message.value.id, b.message.value.id)).collect();
    (pairs, s.driver.proposals_and_validities_for_round(Round::new(1))[0].1)
}

fn main() {
    // Validator 3 is in round 0. Validator 2, the proposer of round 1, proposes 7 and 8 there. Then the application says something
    // else about 7, as a value of round 1 or of round 0.
    for (first, round, then, one_twice) in [(Invalid, 1, Valid, true), (Valid, 1, Invalid, false), (Valid, 0, Invalid, true)] {
        let params = Params { address: N(3), threshold_params: Default::default(), value_payload: ValuePayload::ProposalAndParts, enabled: true };
        let mut s = State::new(Ctx, H, four(), params, 16, 4);
        give(&mut s, Input::StartHeight(H, four(), None, VoteExtensionPolicy::default()));
        for (id, ok) in [(7, first), (8, Valid)] {
            give(&mut s, Input::Proposal(proposal(2, 1, id, Round::Nil)));
            verdict(&mut s, 1, id, ok);
        }
        assert_eq!(held(&s), (vec![(7, 8)], first));
        verdict(&mut s, round, 7, then);
        // The driver holds 7 as valid in each case, also where the last verdict that reached it was `Invalid`.
        assert_eq!(held(&s), (if one_twice { vec![(7, 8), (7, 7)] } else { vec![(7, 8)] }, Valid));
        println!("7 in round 1 {first:?}, then 7 in round {round} {then:?}: evidence {:?}", held(&s).0);
    }
    println!("F2 through core-consensus: a change to valid, and an invalid verdict from an earlier round, make evidence of one proposal twice");
}
