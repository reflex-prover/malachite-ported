//! What the driver may claim once it has stored a vote or a certificate, before it feeds the state machine.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{answer, Output as VKOutput, VoteKeeper, vote_applied, skips};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::state::*;
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::feed::*;
use super::prompt::*;
use super::glue::*;
use super::driver::{Driver, ready, taken, lemma_signed_justifies};
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, one_correct, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label};
use crate::protocol::Tendermint::ghost_log::{Tm, state_of, outs, ins, rules, log_ok, record};
use crate::protocol::ghost_log_handle::GLog;

verus! {

/// `d1` is `d0` once its log records these votes as received.
pub open spec fn heard_votes<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, vs: Seq<SignedVote<Ctx>>) -> bool {
    &&& d1 == (Driver::<Ctx> { log: d1.log, ..d0 })
    &&& d1.held() && stays::<Ctx>(d0, d1)
    &&& d1.st() == (Node::<Sh<Ctx>> { votes: d1.st().votes, ..d0.st() })
    &&& forall|i: int| 0 <= i < vs.len() ==> d1.st().votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message))
    &&& d1.followed() == d0.followed() + receives::<Ctx>(vs)
    &&& d1.heard() == d0.heard() + vs.map_values(|v: SignedVote<Ctx>| t::Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v.message)))
    &&& d1.handed() == d0.handed()
}

/// Records the votes as received.
pub proof fn hear<Ctx: Context>(tracked g: &mut GLog<Tm<Sh<Ctx>>>, d0: Driver<Ctx>, vs: Seq<SignedVote<Ctx>>)
    requires d0.held(), *old(g) == d0.log@,
    ensures forall|d1: Driver<Ctx>| (#[trigger] d1.log@) == *g && d1 == (Driver::<Ctx> { log: d1.log, ..d0 }) ==> heard_votes::<Ctx>(d0, d1, vs),
{
    receive_votes::<Ctx>(g, d0.me(), vs);
    assert forall|d1: Driver<Ctx>| (#[trigger] d1.log@) == *g && d1 == (Driver::<Ctx> { log: d1.log, ..d0 }) implies heard_votes::<Ctx>(d0, d1, vs) by {
        lemma_grow_held::<Ctx>(d0, d1);
    }
}

/// The round certificate made of a certificate's signatures justifies the certificate's round.
pub proof fn lemma_certificate_justifies<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, vs: Seq<SignedVote<Ctx>>, p: spec_fn(Ctx::Address) -> bool, k: VoteType, r: Round, id: ValueId<Ctx>, e: EnterRoundCertificate<Ctx>)
    requires
        quorum(c.vals, p), forall|i: int| 0 <= i < vs.len() ==> s.votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message)),
        forall|i: int| 0 <= i < vs.len() ==> ({
            let m = (#[trigger] vs[i]).message;
            m.typ == k && m.height == c.height && m.round == r && m.value == NilOrVal::Val(id)
        }),
        forall|a: Ctx::Address| #[trigger] p(a) ==> exists|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a,
        e.certificate.height == c.height, e.certificate.round == r, e.enter_round == r, e.certificate.cert_type == RoundCertificateType::Skip,
        e.certificate.round_signatures@.len() == vs.len(),
        forall|i: int| 0 <= i < vs.len() ==> ({
            let g = #[trigger] e.certificate.round_signatures@[i];
            g.vote_type == k && g.value_id == NilOrVal::Val(id) && g.address == vs[i].message.validator_address
        }),
    ensures justifies::<Ctx>(c, s, e),
{
    let y = e.certificate;
    assert forall|i: int| 0 <= i < y.round_signatures@.len() implies {
        let g = #[trigger] y.round_signatures@[i];
        g.vote_type == k && g.value_id == NilOrVal::Val(id) && s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(k), c.height, rv(r), Some(id), g.address))
    } by { assert(s.votes.contains(vote_v::<Ctx>(vs[i].message))); }
    assert forall|a: Ctx::Address| #[trigger] p(a) implies round_signers::<Ctx>(y)(a) by {
        let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a;
        assert(y.round_signatures@[i].address == a);
    }
    lemma_signed_justifies::<Ctx>(c, s, e, k, r, id, p);
}

/// The certificate's signers all cast one of its votes, for its value, in its round.
pub proof fn lemma_commit_votes<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>)
    ensures
        x.spec_votes().len() == x.commit_signatures@.len(),
        forall|i: int| 0 <= i < x.spec_votes().len() ==> ({
            let m = (#[trigger] x.spec_votes()[i]).message;
            m.typ == VoteType::Precommit && m.height == x.height && m.round == x.round && m.value == NilOrVal::Val(x.value_id) && m.validator_address == x.commit_signatures@[i].address
        }),
        forall|a: Ctx::Address| #[trigger] commit_signers::<Ctx>(x)(a) ==> exists|i: int| 0 <= i < x.spec_votes().len() && (#[trigger] x.spec_votes()[i]).message.validator_address == a,
{
    assert forall|a: Ctx::Address| #[trigger] commit_signers::<Ctx>(x)(a) implies exists|i: int| 0 <= i < x.spec_votes().len() && (#[trigger] x.spec_votes()[i]).message.validator_address == a by {
        let i = choose|i: int| 0 <= i < x.commit_signatures@.len() && (#[trigger] x.commit_signatures@[i]).address == a;
        assert(x.spec_votes()[i].message.validator_address == a);
    }
}

pub proof fn lemma_polka_votes<Ctx: Context>(x: PolkaCertificate<Ctx>)
    ensures
        x.spec_votes().len() == x.polka_signatures@.len(),
        forall|i: int| 0 <= i < x.spec_votes().len() ==> ({
            let m = (#[trigger] x.spec_votes()[i]).message;
            m.typ == VoteType::Prevote && m.height == x.height && m.round == x.round && m.value == NilOrVal::Val(x.value_id) && m.validator_address == x.polka_signatures@[i].address
        }),
        forall|a: Ctx::Address| #[trigger] polka_signers::<Ctx>(x)(a) ==> exists|i: int| 0 <= i < x.spec_votes().len() && (#[trigger] x.spec_votes()[i]).message.validator_address == a,
{
    assert forall|a: Ctx::Address| #[trigger] polka_signers::<Ctx>(x)(a) implies exists|i: int| 0 <= i < x.spec_votes().len() && (#[trigger] x.spec_votes()[i]).message.validator_address == a by {
        let i = choose|i: int| 0 <= i < x.polka_signatures@.len() && (#[trigger] x.polka_signatures@[i]).address == a;
        assert(x.spec_votes()[i].message.validator_address == a);
    }
}

/// The certificate's received votes are a quorum.
proof fn lemma_heard_quorum<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, vs: Seq<SignedVote<Ctx>>, p: spec_fn(Ctx::Address) -> bool, k: VoteType, r: Round, id: ValueId<Ctx>)
    requires
        quorum(c.vals, p), forall|i: int| 0 <= i < vs.len() ==> s.votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message)),
        forall|i: int| 0 <= i < vs.len() ==> ({
            let m = (#[trigger] vs[i]).message;
            m.typ == k && m.height == c.height && m.round == r && m.value == NilOrVal::Val(id)
        }),
        forall|a: Ctx::Address| #[trigger] p(a) ==> exists|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a,
    ensures
        n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r), Some(id)),
        n::has_any::<Sh<Ctx>>(c.vals, s.votes, kindv(k), c.height, rv(r)),
        n::has_skip::<Sh<Ctx>>(c.vals, s.votes, c.height, rv(r)),
{
    assert forall|a: Ctx::Address| #[trigger] p(a) implies s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(k), c.height, rv(r), Some(id), a)) by {
        let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a;
        assert(s.votes.contains(vote_v::<Ctx>(vs[i].message)));
    }
    lemma_signers::<Ctx>(c, s, p, kindv(k), rv(r), id);
}

/// What `apply_input` needs, and what `lemma_applied` asks of the rule it follows.
pub open spec fn fit<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>) -> bool {
    &&& taken::<Ctx>(d0, m, dm) && dm.keepers_ok()
    &&& may::<Ctx>(dm, d, false) && no_panic::<Ctx>(dm, d) && dm.owes(one::<Ctx>(d), d0.past()) && amounts_to::<Ctx>(d0, m) == Some(d)
    &&& by_evidence::<Sh<Ctx>>(rule_of::<Ctx>(dm.me(), dm.st(), d, false))
    &&& forall|d2: Driver<Ctx>| d2.round_certificate == dm.round_certificate ==> #[trigger] passport::<Ctx>(d0, step_rules::<Ctx>(dm, d, false), d2)
    &&& called_for::<Ctx>(d0, m, dm, one::<Ctx>(d))
}

/// A stored commit certificate.
pub proof fn lemma_commit_fit<Ctx: Context>(d0: Driver<Ctx>, dh: Driver<Ctx>, dr: Driver<Ctx>, dm: Driver<Ctx>, x: ExtendedCommitCertificate<Ctx>, d: Due<Ctx>)
    requires
        ready::<Ctx>(d0, Input::CommitCertificate(x)), x.height == d0.round_state.height,
        heard_votes::<Ctx>(d0, dh, x.spec_votes()), dr == (Driver::<Ctx> { round_certificate: dr.round_certificate, ..dh }), dr.held(),
        rv(x.round) > rv(d0.round_state.round) ==> (dr.round_certificate matches Some(e) && e.enter_round == x.round), restamped::<Ctx>(d0, dr),
        dm == (Driver::<Ctx> { vote_keeper: dm.vote_keeper, ..dr }),
        poured::<Ctx>(dr.vote_keeper, dm.vote_keeper, x.round, x.spec_votes()), poured_told::<Ctx>(dr.vote_keeper, dm.vote_keeper, x.round, x.spec_votes(), dr.round_state.round),
        forall|q: Round| #[trigger] dm.vote_keeper.commit_certificates.spec_get(q) == (if q == x.round { Some(x) } else { dr.vote_keeper.commit_certificates.spec_get(q) }),
        grown::<Ctx>(dr.vote_keeper, dm.vote_keeper, VoteType::Precommit, x.round, NilOrVal::Val(x.value_id), true),
        d == (x.round, mux_commit::<Ctx>(dr.proposal_keeper, dr.round_state, x.round, x.value_id)),
    ensures fit::<Ctx>(d0, Input::CommitCertificate(x), dm, d),
{
    reveal(amounts_to);
    let m = Input::<Ctx>::CommitCertificate(x);
    let c = d0.me();
    let s = dh.st();
    let (r, id, vs) = (x.round, x.value_id, x.spec_votes());
    assert(dr.me() == c && dr.st() == s && dm.me() == c && dm.st() == s);
    lemma_commit_votes::<Ctx>(x);
    lemma_heard_quorum::<Ctx>(c, s, vs, commit_signers::<Ctx>(x), VoteType::Precommit, r, id);
    lemma_votes_in_pour::<Ctx>(c, dr.vote_keeper, dm.vote_keeper, s, r, vs);
    assert(cert_votes_in::<Ctx>(c, s, x)) by {
        assert forall|i: int| 0 <= i < x.commit_signatures@.len() implies s.votes.contains(n::mkvote::<Sh<Ctx>>(t::Kind::Precommit, c.height, rv(x.round), Some(x.value_id), (#[trigger] x.commit_signatures@[i]).address)) by {
            assert(s.votes.contains(vote_v::<Ctx>(vs[i].message)));
        }
    }
    assert(dm.certificates_held()) by {
        assert forall|q: Round| (#[trigger] dm.vote_keeper.commit_certificates.spec_get(q)) is Some implies cert_votes_in::<Ctx>(c, s, dm.vote_keeper.commit_certificates.spec_get(q)->Some_0) by {
            if q != r { assert(dr.vote_keeper.commit_certificates.spec_get(q) is Some); }
        }
    }
    assert(dm.held());
    assert(taken::<Ctx>(d0, m, dm));
    lemma_place_id::<Ctx>(dm.proposal_keeper.props(r), id);
    let ps = dm.proposal_keeper.props(r);
    let i = place_id::<Ctx>(ps, id);
    if i >= 0 { assert(prop_in::<Ctx>(c, s, ps[i].0.message, ps[i].1 == Validity::Valid)); }
    assert(entitled::<Ctx>(c, s, d));
    assert(may::<Ctx>(dm, d, false));
    lemma_may_no_panic::<Ctx>(dm, d, false);
    lemma_held_keepers::<Ctx>(dm);
    if no_split::<Sh<Ctx>>(c, s) {
        lemma_fair_less::<Sh<Ctx>>(c, d0.st(), s);
        let l = one::<Ctx>(d);
        lemma_votes_more::<Ctx>(c, d0.vote_keeper, d0.st(), s);
        lemma_commit_news::<Ctx>(d0.vote_keeper, dm.vote_keeper, dm.proposal_keeper, dm.round_state, r, id, l);
        lemma_arrived::<Ctx>(c, d0.vote_keeper, dm.vote_keeper, dm.proposal_keeper, dm.round_state, s, VoteType::Precommit, r, NilOrVal::Val(id), true, l);
        lemma_spoken::<Ctx>(c, d0.vote_keeper, dm.vote_keeper, s, VoteType::Precommit, r, NilOrVal::Val(id), true);
    }
    assert(dm.owes(one::<Ctx>(d), d0.past()));
    lemma_passport::<Ctx>(d0, dm, d, r);
    if !reached_any::<Ctx>(d0.vote_keeper, d0.round_state.round, VoteType::Precommit) && reached_any::<Ctx>(dm.vote_keeper, d0.round_state.round, VoteType::Precommit) {
        lemma_commit_calls::<Ctx>(d0.vote_keeper, dm.vote_keeper, dm.proposal_keeper, dm.round_state, r, vs, id);
        assert(one::<Ctx>(d).contains(d));
    }
}

/// A step that enters a round enters the one its certificate is for.
proof fn lemma_passport<Ctx: Context>(d0: Driver<Ctx>, dm: Driver<Ctx>, d: Due<Ctx>, r: Round)
    requires
        dm.round_state == d0.round_state, !(d.1 is TimeoutPrecommit), restamped::<Ctx>(d0, dm),
        d.1 matches RoundInput::SkipRound(q) ==> q == r && (rv(r) > rv(d0.round_state.round) ==> (dm.round_certificate matches Some(e) && e.enter_round == r)),
    ensures forall|d2: Driver<Ctx>| d2.round_certificate == dm.round_certificate ==> #[trigger] passport::<Ctx>(d0, step_rules::<Ctx>(dm, d, false), d2),
{
    let sr = step_rules::<Ctx>(dm, d, false);
    assert forall|d2: Driver<Ctx>| d2.round_certificate == dm.round_certificate implies #[trigger] passport::<Ctx>(d0, sr, d2) by {
        assert forall|q: int| #[trigger] sr.contains(Label::<Sh<Ctx>>::SkipTo(q)) implies (d2.round_certificate matches Some(e) && rv(e.enter_round) == q) by {
            assert(sr[0] == Label::<Sh<Ctx>>::SkipTo(q));
        }
        if sr.contains(Label::<Sh<Ctx>>::TimeoutPrecommit) { assert(sr[0] == Label::<Sh<Ctx>>::TimeoutPrecommit); }
    }
}

/// A stored polka certificate, and what the multiplexer picks for it.
pub proof fn lemma_polka_fit<Ctx: Context>(d0: Driver<Ctx>, dh: Driver<Ctx>, dr: Driver<Ctx>, dm: Driver<Ctx>, x: PolkaCertificate<Ctx>, o: Option<Due<Ctx>>)
    requires
        ready::<Ctx>(d0, Input::PolkaCertificate(x)), x.height == d0.round_state.height,
        heard_votes::<Ctx>(d0, dh, x.spec_votes()), dr == (Driver::<Ctx> { round_certificate: dr.round_certificate, ..dh }), dr.held(),
        rv(x.round) > rv(d0.round_state.round) ==> (dr.round_certificate matches Some(e) && e.enter_round == x.round), restamped::<Ctx>(d0, dr),
        dm == (Driver::<Ctx> { vote_keeper: dm.vote_keeper, ..dr }),
        poured::<Ctx>(dr.vote_keeper, dm.vote_keeper, x.round, x.spec_votes()), poured_told::<Ctx>(dr.vote_keeper, dm.vote_keeper, x.round, x.spec_votes(), dr.round_state.round),
        dm.vote_keeper.commit_certificates == dr.vote_keeper.commit_certificates,
        grown::<Ctx>(dr.vote_keeper, dm.vote_keeper, VoteType::Prevote, x.round, NilOrVal::Val(x.value_id), true),
        o == mux_polka::<Ctx>(dr.proposal_keeper, dr.round_state, x.round, x.value_id),
    ensures
        taken::<Ctx>(d0, Input::PolkaCertificate(x), dm),
        o matches Some(d) ==> fit::<Ctx>(d0, Input::PolkaCertificate(x), dm, d),
        o is None ==> dm.owes(ISet::empty(), d0.past()) && amounts_to::<Ctx>(d0, Input::PolkaCertificate(x)) is None && called_for::<Ctx>(d0, Input::PolkaCertificate(x), dm, ISet::empty()),
{
    reveal(amounts_to);
    let m = Input::<Ctx>::PolkaCertificate(x);
    let c = d0.me();
    let s = dh.st();
    let (r, id, vs) = (x.round, x.value_id, x.spec_votes());
    assert(dr.me() == c && dr.st() == s && dm.me() == c && dm.st() == s);
    lemma_polka_votes::<Ctx>(x);
    lemma_heard_quorum::<Ctx>(c, s, vs, polka_signers::<Ctx>(x), VoteType::Prevote, r, id);
    lemma_votes_in_pour::<Ctx>(c, dr.vote_keeper, dm.vote_keeper, s, r, vs);
    lemma_certificates_more::<Ctx>(dr, dm);
    assert(dm.held());
    assert(taken::<Ctx>(d0, m, dm));
    lemma_held_keepers::<Ctx>(dm);
    let l = match o { Some(d) => one::<Ctx>(d), None => ISet::empty() };
    lemma_polka_calls::<Ctx>(d0.vote_keeper, dm.vote_keeper, d0.round_state.round, r, vs, NilOrVal::Val(id));
    if no_split::<Sh<Ctx>>(c, s) {
        lemma_fair_less::<Sh<Ctx>>(c, d0.st(), s);
        lemma_votes_more::<Ctx>(c, d0.vote_keeper, d0.st(), s);
        lemma_polka_kept::<Ctx>(d0.vote_keeper, dm.vote_keeper, x);
        lemma_polka_news::<Ctx>(c, d0.vote_keeper, dm.vote_keeper, dm.proposal_keeper, dm.round_state, s, r, id, l);
        lemma_arrived::<Ctx>(c, d0.vote_keeper, dm.vote_keeper, dm.proposal_keeper, dm.round_state, s, VoteType::Prevote, r, NilOrVal::Val(id), true, l);
        lemma_spoken::<Ctx>(c, d0.vote_keeper, dm.vote_keeper, s, VoteType::Prevote, r, NilOrVal::Val(id), true);
    }
    assert(dm.owes(l, d0.past()));
    if let Some(d) = o {
        let ps = dm.proposal_keeper.props(dm.round_state.round);
        let i = place_id::<Ctx>(ps, id);
        lemma_place_id::<Ctx>(ps, id);
        if i >= 0 { assert(prop_in::<Ctx>(c, s, ps[i].0.message, ps[i].1 == Validity::Valid)); }
        assert(entitled::<Ctx>(c, s, d));
        assert(may::<Ctx>(dm, d, false));
        lemma_may_no_panic::<Ctx>(dm, d, false);
        lemma_passport::<Ctx>(d0, dm, d, r);
    }
}

/// A stored vote.
pub proof fn lemma_vote_taken<Ctx: Context>(d0: Driver<Ctx>, dh: Driver<Ctx>, dk: Driver<Ctx>, v: SignedVote<Ctx>, o: Option<VKOutput<ValueId<Ctx>>>)
    requires
        ready::<Ctx>(d0, Input::Vote(v)), refusal::<Ctx>(d0, Input::Vote(v)) is None,
        heard_votes::<Ctx>(d0, dh, seq![v]), dk == (Driver::<Ctx> { vote_keeper: dk.vote_keeper, ..dh }),
        vote_applied::<Ctx>(d0.vote_keeper, dk.vote_keeper, v, d0.round_state.round, false, o),
    ensures
        taken::<Ctx>(d0, Input::Vote(v), dk), dk.held(), o == answer::<Ctx>(d0.vote_keeper, v, d0.round_state.round, false),
        o is None ==> dk.owes(ISet::empty(), d0.past()) && amounts_to::<Ctx>(d0, Input::Vote(v)) is None && called_for::<Ctx>(d0, Input::Vote(v), dk, ISet::empty()),
        dk.round_certificate == d0.round_certificate, o matches Some(VKOutput::SkipRound(_)) ==> rv(v.message.round) > rv(d0.round_state.round),
        o matches Some(x) ==> holds::<Ctx>(dk.vote_keeper, v.message.round, x) && about::<Ctx>(v.message.typ, v.message.value, x) && (x matches VKOutput::SkipRound(q) ==> q == v.message.round),
        o matches Some(VKOutput::PrecommitValue(_)) ==> skips::<Ctx>(dk.vote_keeper.vals(), dk.vote_keeper.kv(v.message.round)),
{
    reveal(amounts_to);
    let c = d0.me();
    let s = dh.st();
    assert(dk.me() == c && dk.st() == s);
    assert(s.votes.contains(vote_v::<Ctx>(seq![v][0].message)));
    lemma_votes_in_vote::<Ctx>(c, dh.vote_keeper, dk.vote_keeper, s, v, d0.round_state.round, false, o);
    lemma_certificates_more::<Ctx>(dh, dk);
    assert(dk.held());
    lemma_vote_grown::<Ctx>(d0.vote_keeper, dk.vote_keeper, v, d0.round_state.round, false, o);
    lemma_reached_weaker::<Ctx>(dk.vote_keeper, v.message.round, v.message.typ, v.message.value);
    if let Some(x) = o { assert(dk.vote_keeper.said(v.message.round, x)); }
    let q = d0.round_state.round;
    if o is None && !reached_any::<Ctx>(d0.vote_keeper, q, VoteType::Precommit) && reached_any::<Ctx>(dk.vote_keeper, q, VoteType::Precommit) {
        lemma_vote_calls::<Ctx>(d0.vote_keeper, dk.vote_keeper, dk.proposal_keeper, d0.round_state, v, o);
    }
    if o is None && no_split::<Sh<Ctx>>(c, s) {
        lemma_fair_less::<Sh<Ctx>>(c, d0.st(), s);
        lemma_vote_settled::<Ctx>(d0, dk, s, v, o, ISet::empty());
    }
}

/// `d1` is `d0` once its log records the proposal as received, with the application's verdict.
pub open spec fn heard_proposal<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, p: SignedProposal<Ctx>, ok: Validity) -> bool {
    let msg = Input::<Ctx>::Proposal(p, ok);
    let x = (prop_v::<Ctx>(p.message), ok == Validity::Valid);
    &&& d1 == (Driver::<Ctx> { log: d1.log, ..d0 })
    &&& d1.held() && stays::<Ctx>(d0, d1)
    &&& d1.st() == (Node::<Sh<Ctx>> { props: d0.st().props.insert(x), ..d0.st() })
    &&& d1.followed() == d0.followed() + received::<Ctx>(msg)
    &&& d1.heard() == d0.heard() + messages::<Ctx>(msg)
    &&& d1.handed() == d0.handed()
}

/// The proposal is in the log: records it.
pub proof fn hear_proposal<Ctx: Context>(tracked g: &mut GLog<Tm<Sh<Ctx>>>, d0: Driver<Ctx>, p: SignedProposal<Ctx>, ok: Validity)
    requires
        *old(g) == d0.log@, ready::<Ctx>(d0, Input::Proposal(p, ok)), refusal::<Ctx>(d0, Input::Proposal(p, ok)) is None,
    ensures
        forall|d1: Driver<Ctx>| d1 == (Driver::<Ctx> { log: d1.log, ..d0 }) && (#[trigger] d1.log@) == *g ==> heard_proposal::<Ctx>(d0, d1, p, ok),
        prop_in::<Ctx>(d0.me(), state_of::<Sh<Ctx>>(*g), p.message, ok == Validity::Valid),
        one_proposer::<Ctx>(d0.proposal_keeper.props(p.message.round), p),
{
    let c = d0.me();
    let s0 = d0.st();
    let q = prop_v::<Ctx>(p.message);
    let v = ok == Validity::Valid;
    record::<Sh<Ctx>>(g, c, Label::ReceiveProp(q, v), Node { props: s0.props.insert((q, v)), ..s0 }, Seq::empty());
    assert forall|d1: Driver<Ctx>| d1 == (Driver::<Ctx> { log: d1.log, ..d0 }) && (#[trigger] d1.log@) == *g implies heard_proposal::<Ctx>(d0, d1, p, ok) by {
        let msg = Input::<Ctx>::Proposal(p, ok);
        lemma_grow_held::<Ctx>(d0, d1);
        assert(d1.followed() =~= d0.followed() + received::<Ctx>(msg));
        assert(d1.heard() =~= d0.heard() + messages::<Ctx>(msg));
        assert(d1.handed() =~= d0.handed());
    }
    let ps = d0.proposal_keeper.props(p.message.round);
    assert(one_proposer::<Ctx>(ps, p)) by {
        if ps.len() > 0 { let x = ps[0]; assert(prop_in::<Ctx>(c, s0, x.0.message, x.1 == Validity::Valid)); }
    }
}

/// The proposal is stored, and the multiplexer has said what is to be done about it.
pub proof fn lemma_proposal_fit<Ctx: Context>(d0: Driver<Ctx>, dm: Driver<Ctx>, p: SignedProposal<Ctx>, ok: Validity, x: RoundInput<Ctx>)
    requires
        taken::<Ctx>(d0, Input::Proposal(p, ok), dm), dm.keepers_ok(), dm.owes(one::<Ctx>((p.message.round, x)), d0.past()), dm.round_certificate == d0.round_certificate,
        amounts_to::<Ctx>(d0, Input::Proposal(p, ok)) == Some((p.message.round, x)), mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok) == Some(x),
        may::<Ctx>(dm, (p.message.round, x), false), no_panic::<Ctx>(dm, (p.message.round, x)), called_for::<Ctx>(d0, Input::Proposal(p, ok), dm, one::<Ctx>((p.message.round, x))),
    ensures fit::<Ctx>(d0, Input::Proposal(p, ok), dm, (p.message.round, x)), stamped::<Ctx>(d0, Input::Proposal(p, ok), dm),
{
    let m = Input::<Ctx>::Proposal(p, ok);
    let d = (p.message.round, x);
    let sr = step_rules::<Ctx>(dm, d, false);
    let l = rule_of::<Ctx>(dm.me(), dm.st(), d, false);
    assert(!(l is SkipTo) && !(l is TimeoutPrecommit));
    assert forall|d2: Driver<Ctx>| d2.round_certificate == dm.round_certificate implies #[trigger] passport::<Ctx>(d0, sr, d2) by {
        assert forall|y: Label<Sh<Ctx>>| #[trigger] sr.contains(y) implies y == l by {}
    }
}

pub proof fn lemma_proposal_taken<Ctx: Context>(d0: Driver<Ctx>, dr: Driver<Ctx>, dm: Driver<Ctx>, p: SignedProposal<Ctx>, ok: Validity, picked: Option<RoundInput<Ctx>>)
    requires
        ready::<Ctx>(d0, Input::Proposal(p, ok)), refusal::<Ctx>(d0, Input::Proposal(p, ok)) is None, heard_proposal::<Ctx>(d0, dr, p, ok),
        prop_in::<Ctx>(d0.me(), dr.st(), p.message, ok == Validity::Valid),
        dm == (Driver::<Ctx> { proposal_keeper: dm.proposal_keeper, ..dr }), proposal_kept::<Ctx>(dr.proposal_keeper, dm.proposal_keeper, p, ok),
        picked == mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok),
    ensures
        taken::<Ctx>(d0, Input::Proposal(p, ok), dm), dm.owes(match picked { Some(x) => one::<Ctx>((p.message.round, x)), None => ISet::empty() }, d0.past()),
        amounts_to::<Ctx>(d0, Input::Proposal(p, ok)) == (match picked { Some(x) => Some((p.message.round, x)), None => None }),
        picked matches Some(x) ==> may::<Ctx>(dm, (p.message.round, x), false) && no_panic::<Ctx>(dm, (p.message.round, x)),
        called_for::<Ctx>(d0, Input::Proposal(p, ok), dm, match picked { Some(x) => one::<Ctx>((p.message.round, x)), None => ISet::empty() }),
{
    let c = d0.me();
    let s = dr.st();
    let r = p.message.round;
    assert(dm.me() == c && dm.st() == s);
    lemma_props_in_prop::<Ctx>(c, dr.proposal_keeper, dm.proposal_keeper, s, p, ok);
    assert(dm.held());
    let l = match picked { Some(x) => one::<Ctx>((r, x)), None => ISet::empty() };
    reveal(amounts_to);
    if no_split::<Sh<Ctx>>(c, s) { lemma_fair_less::<Sh<Ctx>>(c, d0.st(), s); }
    if dm.live() && no_split::<Sh<Ctx>>(c, s) {
        lemma_prop_arrived::<Ctx>(c, dm.vote_keeper, dr.proposal_keeper, dm.proposal_keeper, dm.round_state, s, p, ok, l);
    }
    lemma_prop_grounded::<Ctx>(c, dm.vote_keeper, dm.round_state, s, p.message, ok);
    let rs = d0.round_state;
    if d0.live() && r == rs.round && rs.step == Step::Propose && ready_for_vote::<Ctx>(d0.vote_keeper, rs, p.message) {
        lemma_prop_calls::<Ctx>(d0.vote_keeper, rs, p.message, ok);
        assert(l.contains((r, picked->Some_0)));
    }
    if let Some(x) = picked {
        assert(may::<Ctx>(dm, (r, x), false));
        lemma_may_no_panic::<Ctx>(dm, (r, x), false);
    }
}

/// What the multiplexer makes of the keeper's output.
pub proof fn lemma_vote_fit<Ctx: Context>(d0: Driver<Ctx>, dh: Driver<Ctx>, dk: Driver<Ctx>, dm: Driver<Ctx>, v: SignedVote<Ctx>, o: VKOutput<ValueId<Ctx>>, d: Due<Ctx>)
    requires
        ready::<Ctx>(d0, Input::Vote(v)), refusal::<Ctx>(d0, Input::Vote(v)) is None,
        heard_votes::<Ctx>(d0, dh, seq![v]), dk == (Driver::<Ctx> { vote_keeper: dk.vote_keeper, ..dh }),
        vote_applied::<Ctx>(d0.vote_keeper, dk.vote_keeper, v, d0.round_state.round, false, Some(o)),
        taken::<Ctx>(d0, Input::Vote(v), dk), holds::<Ctx>(dk.vote_keeper, v.message.round, o),
        dm == (Driver::<Ctx> { round_certificate: dm.round_certificate, ..dk }), dm.held(),
        o is SkipRound || (o is PrecommitValue && rv(v.message.round) > rv(d0.round_state.round)) ==> (dm.round_certificate matches Some(e) && e.enter_round == v.message.round),
        restamped::<Ctx>(d0, dm),
        d == mux_threshold::<Ctx>(dm.proposal_keeper, dm.round_state, o, v.message.round),
    ensures fit::<Ctx>(d0, Input::Vote(v), dm, d),
{
    let c = d0.me();
    let s = dh.st();
    let r = v.message.round;
    assert(dk.me() == c && dk.st() == s && dm.me() == c && dm.st() == s);
    assert(taken::<Ctx>(d0, Input::Vote(v), dm));
    lemma_threshold_grounded::<Ctx>(c, dk.vote_keeper, dm.proposal_keeper, dm.round_state, s, o, r);
    if let VKOutput::PrecommitValue(id) = o {
        let ps = dm.proposal_keeper.props(r);
        lemma_place_id::<Ctx>(ps, id);
        let i = place_id::<Ctx>(ps, id);
        if i >= 0 { assert(prop_in::<Ctx>(c, s, ps[i].0.message, ps[i].1 == Validity::Valid)); }
    }
    assert(may::<Ctx>(dm, d, false));
    lemma_may_no_panic::<Ctx>(dm, d, false);
    lemma_held_keepers::<Ctx>(dm);
    if no_split::<Sh<Ctx>>(c, s) {
        lemma_fair_less::<Sh<Ctx>>(c, d0.st(), s);
        lemma_vote_settled::<Ctx>(d0, dk, s, v, Some(o), one::<Ctx>(d));
    }
    reveal(amounts_to);
    assert(dm.owes(one::<Ctx>(d), d0.past()));
    lemma_passport::<Ctx>(d0, dm, d, r);
    let q = d0.round_state.round;
    if !reached_any::<Ctx>(d0.vote_keeper, q, VoteType::Precommit) && reached_any::<Ctx>(dk.vote_keeper, q, VoteType::Precommit) {
        lemma_vote_calls::<Ctx>(d0.vote_keeper, dk.vote_keeper, dm.proposal_keeper, d0.round_state, v, Some(o));
        assert(one::<Ctx>(d).contains(d));
    }
}

} // verus!
