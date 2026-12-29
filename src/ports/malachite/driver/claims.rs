//! What the driver claims: the premises on its host, and what one call of `process` does.
use vstd::prelude::*;
use super::super::reference::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::evidence::with_pair;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied, answer, says_of, skips, in_pairs, two_thirds};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::Output as RoundOutput;
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::output::*;
use super::error::Error;
use super::proposal_keeper::*;
use super::proposal_keeper::EvidenceMap as ProposalEvidenceMap;
use super::super::votekeeper::evidence::{EvidenceMap as VoteEvidenceMap, MAX_EVIDENCE_PER_VALIDATOR};
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::driver::Driver;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, one_correct, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::safety::keeps;
use crate::protocol::Tendermint::node::{Me, Node, Label};
use crate::protocol::Tendermint::ghost_log::{Tm, Who, Act, state_of, outs, ins, rules, log_ok, record};
use crate::protocol::ghost_log_handle::GLog;

verus! {

// ---------------------------------------------------------------
// The driver and its log
// ---------------------------------------------------------------

impl<Ctx: Context> Driver<Ctx> {
    /// The process this driver is.
    pub open spec fn me(self) -> Me<Sh<Ctx>> { match self.log@.consts() { Who::Correct(c) => c, _ => arbitrary() } }

    /// The process's state, as its log records it.
    pub open spec fn st(self) -> Node<Sh<Ctx>> { state_of::<Sh<Ctx>>(self.log@) }

    /// Everything handed out so far.
    pub open spec fn handed(self) -> Seq<t::Out<Sh<Ctx>>> { outs::<Sh<Ctx>>(self.log@@) }

    /// Every message taken in so far.
    pub open spec fn heard(self) -> Seq<t::Msg<Sh<Ctx>>> { ins::<Sh<Ctx>>(self.log@@) }

    /// The rules followed so far.
    pub open spec fn followed(self) -> Seq<Label<Sh<Ctx>>> { rules::<Sh<Ctx>>(self.log@@) }

    /// A proposer is set, and is a validator. Without one the state machine is not run.
    pub open spec fn live(self) -> bool { self.proposer matches Some(p) && member(powers(self.validator_set.vals()), p) }

    /// The keepers are sound, whatever the round state.
    pub open spec fn keepers_ok(self) -> bool {
        &&& self.vote_keeper.wf() && self.proposal_keeper.wf()
        &&& forall|r: Round, i: int| 0 <= i < self.proposal_keeper.props(r).len() ==> (#[trigger] self.proposal_keeper.props(r)[i]).0.message.height == self.round_state.height
    }

    /// The state the driver is in, in the specification's words: what its own fields say, and the log's where the code keeps less.
    pub open spec fn state(self) -> Node<Sh<Ctx>> {
        Node {
            round: self.st().round, // [replay]
            step: stepv(self.round_state.step), // [code]
            locked: at_v::<Ctx>(self.round_state.locked), // [code]
            valid: at_v::<Ctx>(self.round_state.valid), // [code]
            decision: at_v::<Ctx>(self.round_state.decision), // [code]
            asked: self.st().asked, // [replay]
            timers: timers_v(self.round_state.scheduled_timeouts), // [code]
            votes: self.st().votes, // [replay]
            props: self.st().props, // [replay]
        }
    }

    /// StateMatch: the fields the code keeps are the log's, and this is what it keeps of the others.
    /// - `round`: when: once a validator is the round's proposer; relation: it is `round_state.round`. Before the first round the
    ///   code has no round, no proposer and the step `Unstarted`, and the log has round 0.
    /// - `asked`: when: never; relation: none. The code does not remember whether it asked its host for a value.
    /// - `votes`: when: always; relation: every vote the keeper stores, and every vote of a stored certificate, is one of these. The
    ///   keeper stores fewer: the first of a validator, for its kind and round, unless a certificate contradicts it.
    /// - `props`: when: always; relation: every stored proposal, with its verdict, is one of these. The keeper stores each once, with
    ///   the better verdict.
    pub open spec fn state_match(self) -> bool {
        let c = self.me();
        let s = self.st();
        let rs = self.round_state;
        &&& same::<Ctx>(rs, s)
        &&& votes_in::<Ctx>(c, self.vote_keeper, s) && self.certificates_held()
        &&& props_in::<Ctx>(c, self.proposal_keeper, s)
        &&& self.live() ==> rs.round != Round::Nil && rv(rs.round) == s.round
        &&& self.proposer is None ==> rs.round == Round::Nil && rs.step == Step::Unstarted && s.round == 0
    }

    /// Every field agrees with the log. Holds between any two steps of the driver.
    pub open spec fn held(self) -> bool {
        let c = self.me();
        let s = self.st();
        let rs = self.round_state;
        &&& log_ok::<Sh<Ctx>>(self.log@, c)
        &&& c.addr == self.address && c.height == rs.height && c.vals == powers(self.validator_set.vals())
        &&& self.vote_keeper.validator_set == self.validator_set && standard(self.threshold_params)
        &&& self.state_match()
        &&& sane::<Sh<Ctx>>(s) && decided_as::<Sh<Ctx>>(self.handed(), s) && own_words::<Sh<Ctx>>(self.handed(), c)
        &&& last_ok::<Ctx>(self.last_prevote, VoteType::Prevote, c, s, 2)
        &&& last_ok::<Ctx>(self.last_precommit, VoteType::Precommit, c, s, 3)
        &&& forall|j: int| 0 <= j < self.pending_inputs@.len() ==> grounded::<Ctx>(c, s, #[trigger] self.pending_inputs@[j])
        &&& self.round_certificate matches Some(e) ==> justifies::<Ctx>(c, s, e)
    }

    /// What the driver holds and where it stands, for the call that begins here.
    pub open spec fn past(self) -> Past<Ctx> { Past { vk: self.vote_keeper, pk: self.proposal_keeper, rs: self.round_state } }

    /// A host that kept to the order gave nothing before the first round, and named a validator.
    pub open spec fn on_course(self) -> bool {
        self.orderly@ ==> (self.proposer is None ==> nothing_yet::<Ctx>(self.vote_keeper, self.proposal_keeper)) && (self.proposer is Some ==> self.live())
    }

    /// While a call is worked off: `l` still waits, and all else that applies was left undone before the call, when the driver was `z`.
    pub open spec fn owes(self, l: Todo<Ctx>, z: Past<Ctx>) -> bool {
        &&& self.on_course()
        &&& no_split::<Sh<Ctx>>(self.me(), self.st()) ==> {
                &&& spoken::<Ctx>(self.vote_keeper)
                &&& self.live() ==> settled_but::<Ctx>(self.vote_keeper, self.proposal_keeper, self.round_state, l, Some(z))
            }
    }

    /// The stored certificates' votes were received.
    pub open spec fn certificates_held(self) -> bool {
        forall|r: Round| (#[trigger] self.vote_keeper.commit_certificates.spec_get(r)) matches Some(x) ==> cert_votes_in::<Ctx>(self.me(), self.st(), x)
    }

    /// The driver between two calls.
    pub open spec fn wf(self) -> bool {
        &&& self.held()
        &&& self.pending_inputs@.len() == 0
        &&& self.on_course()
        &&& no_split::<Sh<Ctx>>(self.me(), self.st()) ==> {
                &&& spoken::<Ctx>(self.vote_keeper)
                // nothing the host did forfeits the claim that nothing is left undone
                &&& self.orderly@ && self.proposer is Some ==> settled_but::<Ctx>(self.vote_keeper, self.proposal_keeper, self.round_state, ISet::empty(), None)
            }
    }
}

/// Under StateMatch the two readings of the state are one.
pub proof fn lemma_state<Ctx: Context>(d: Driver<Ctx>)
    requires d.state_match(),
    ensures d.state() == d.st(),
{
}

/// A lock and a valid value are not of a round later than the process's, and of this round only once it precommits.
pub open spec fn sane<D: Dom>(s: Node<D>) -> bool {
    let ok = |l: Option<t::At<D>>| l matches Some(a) ==> 0 <= a.round <= s.round && (a.round == s.round ==> n::rank(s.step) >= 3);
    0 <= s.round && ok(s.locked) && ok(s.valid)
}

/// Whatever decision was handed out is the process's decision.
pub open spec fn decided_as<D: Dom>(xs: Seq<t::Out<D>>, s: Node<D>) -> bool {
    forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k] matches t::Out::Decide(r, p) ==> s.decision == Some(t::At::<D> { value: p.value, round: p.round }))
}

/// Whatever message was handed out is in the process's own name, for its height.
pub open spec fn own_words<D: Dom>(xs: Seq<t::Out<D>>, c: Me<D>) -> bool {
    forall|k: int| 0 <= k < xs.len() ==> match #[trigger] xs[k] {
        t::Out::Net(t::Msg::Vote(v)) => v.from == c.addr && v.height == c.height,
        t::Out::Net(t::Msg::Prop(p)) => p.from == c.addr && p.height == c.height,
        _ => true,
    }
}

/// Every rule keeps this, and takes back nothing.
pub proof fn lemma_rule_sane<D: Dom>(c: Me<D>, s: Node<D>, l: Label<D>, s1: Node<D>, out: Seq<t::Out<D>>, xs: Seq<t::Out<D>>)
    requires n::rule::<D>(c, s, l, s1, out), sane::<D>(s), decided_as::<D>(xs, s), own_words::<D>(xs, c), s.decision is Some ==> s.step == n::Step::Commit,
    ensures sane::<D>(s1), decided_as::<D>(xs + out, s1), own_words::<D>(xs + out, c), keeps::<D>(s, s1),
{
    assert forall|k: int| 0 <= k < (xs + out).len() implies (#[trigger] (xs + out)[k] matches t::Out::Decide(r, p) ==> s1.decision == Some(t::At::<D> { value: p.value, round: p.round })) by {
        if k < xs.len() { assert((xs + out)[k] == xs[k]); } else { assert((xs + out)[k] == out[k - xs.len()]); }
    }
    assert forall|k: int| 0 <= k < (xs + out).len() implies match #[trigger] (xs + out)[k] {
        t::Out::Net(t::Msg::Vote(v)) => v.from == c.addr && v.height == c.height,
        t::Out::Net(t::Msg::Prop(p)) => p.from == c.addr && p.height == c.height,
        _ => true,
    } by {
        if k < xs.len() { assert((xs + out)[k] == xs[k]); } else { assert((xs + out)[k] == out[k - xs.len()]); }
    }
}

pub open spec fn cert_votes_in<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, x: ExtendedCommitCertificate<Ctx>) -> bool {
    &&& quorum(c.vals, commit_signers::<Ctx>(x))
    &&& forall|i: int| 0 <= i < x.commit_signatures@.len() ==> s.votes.contains(n::mkvote::<Sh<Ctx>>(t::Kind::Precommit, c.height, rv(x.round), Some(x.value_id), (#[trigger] x.commit_signatures@[i]).address))
}

/// The last vote cast is of a round the process left, or of this round, whose step it ended.
pub open spec fn last_ok<Ctx: Context>(last: Option<Vote<Ctx>>, k: VoteType, c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, step: int) -> bool {
    last matches Some(v) ==> v.typ == k && v.height == c.height && (rv(v.round) < s.round || (rv(v.round) == s.round && n::rank(s.step) >= step))
}

/// Nothing of the height is kept: no vote, no answer given, no certificate of either kind, no proposal.
pub open spec fn nothing_yet<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>) -> bool {
    &&& forall|r: Round| (#[trigger] vk.kv(r)).len() == 0
    &&& forall|r: Round, o: VKOutput<ValueId<Ctx>>| !#[trigger] vk.said(r, o)
    &&& forall|r: Round| (#[trigger] vk.polka(r)) is None
    &&& forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) is None
    &&& forall|r: Round| (#[trigger] pk.props(r)).len() == 0
}

/// The validators whose signature is in a round certificate.
pub open spec fn round_signers<Ctx: Context>(e: RoundCertificate<Ctx>) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < e.round_signatures@.len() && (#[trigger] e.round_signatures@[i]).address == a
}

/// The certificate justifies entering its round: its votes were received, and they are of more than one third of the
/// voting power in that round, or more than two thirds of precommits in the round before.
pub open spec fn justifies<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, e: EnterRoundCertificate<Ctx>) -> bool {
    let x = e.certificate;
    &&& x.height == c.height
    &&& forall|i: int| 0 <= i < x.round_signatures@.len() ==> {
        let g = #[trigger] x.round_signatures@[i];
        &&& s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(g.vote_type), c.height, rv(x.round), idv(g.value_id), g.address))
        &&& x.cert_type == RoundCertificateType::Precommit ==> g.vote_type == VoteType::Precommit
    }
    &&& match x.cert_type {
        RoundCertificateType::Skip => e.enter_round == x.round && one_correct(c.vals, round_signers::<Ctx>(x)),
        RoundCertificateType::Precommit => rv(e.enter_round) == rv(x.round) + 1 && quorum(c.vals, round_signers::<Ctx>(x)),
    }
}

// ---------------------------------------------------------------
// The host's side
// ---------------------------------------------------------------

pub open spec fn commit_signers<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < x.commit_signatures@.len() && (#[trigger] x.commit_signatures@[i]).address == a
}

pub open spec fn polka_signers<Ctx: Context>(x: PolkaCertificate<Ctx>) -> spec_fn(Ctx::Address) -> bool {
    |a: Ctx::Address| exists|i: int| 0 <= i < x.polka_signatures@.len() && (#[trigger] x.polka_signatures@[i]).address == a
}

/// What the host must see to, for the input it gives. Each clause is argued in docs/ghost-log/malachite/host-contract.md.
pub open spec fn host_ok<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> bool {
    let c = d.me();
    let s = d.st();
    // a height ends before its last representable round
    &&& rv(d.round_state.round) < u32::MAX
    &&& match msg {
        // the height is the driver's; a validator is named only for the round the driver asked to start, and is its proposer
        Input::NewRound(h, r, p) => h == c.height && (member(c.vals, p) ==> s.step == n::Step::Unstarted && r != Round::Nil && rv(r) == s.round && p == (c.proposer)(s.round)),
        // a value is given once, when asked for
        Input::ProposeValue(r, v) => s.step == n::Step::Propose && rv(r) == s.round ==> s.asked,
        // a proposal is its round's proposer's
        Input::Proposal(p, ok) => p.message.height == c.height ==> p.message.round != Round::Nil && p.message.validator_address == (c.proposer)(rv(p.message.round)),
        Input::Vote(v) => v.message.height == c.height ==> v.message.round != Round::Nil,
        // certificates were checked
        Input::CommitCertificate(x) => x.height == c.height ==> x.round != Round::Nil && quorum(c.vals, commit_signers::<Ctx>(x)),
        Input::PolkaCertificate(x) => x.height == c.height ==> x.round != Round::Nil && quorum(c.vals, polka_signers::<Ctx>(x)),
        Input::TimeoutElapsed(_) => true,
        Input::SyncDecision(p) => p.height == c.height,
    }
}

/// The host keeps to the order in which nothing is dropped: it names a validator as proposer, and gives nothing else
/// before the first round is started.
pub open spec fn in_order<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> bool {
    match msg { Input::NewRound(_, _, p) => member(d.me().vals, p), _ => d.proposer is Some }
}

// ---------------------------------------------------------------
// What a call does
// ---------------------------------------------------------------

/// Eligibility of messages for this instance. No sync request or local command carries a network message.
pub open spec fn eligible<Ctx: Context>(c: Me<Sh<Ctx>>, m: Input<Ctx>) -> bool {
    match m {
        Input::Vote(v) => v.message.height == c.height && member(c.vals, v.message.validator_address),
        Input::Proposal(p, _) => p.message.height == c.height,
        Input::CommitCertificate(x) => x.height == c.height,
        Input::PolkaCertificate(x) => x.height == c.height,
        _ => false,
    }
}

/// The input is refused, and nothing changes.
pub open spec fn refusal<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> Option<Error<Ctx>> {
    let h = d.round_state.height;
    match msg {
        Input::Proposal(p, _) => if p.message.height != h { Some(Error::InvalidProposalHeight { proposal_height: p.message.height, consensus_height: h }) } else { None },
        Input::Vote(v) => if v.message.height != h { Some(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: h }) }
            else if !member(d.me().vals, v.message.validator_address) { Some(Error::ValidatorNotFound(v.message.validator_address)) } else { None },
        Input::CommitCertificate(x) => if x.height != h { Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }) } else { None },
        Input::PolkaCertificate(x) => if x.height != h { Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }) } else { None },
        Input::SyncDecision(p) => if !certified::<Ctx>(d.vote_keeper, p.round, pid::<Ctx>(p)) { Some(Error::CertificateNotFound { round: p.round, value_id: pid::<Ctx>(p) }) } else { None },
        _ => None,
    }
}

/// Why the state machine is not run.
pub open spec fn no_proposer<Ctx: Context>(d: Driver<Ctx>) -> Error<Ctx> {
    match d.proposer { None => Error::NoProposer(d.round_state.height, d.round_state.round), Some(p) => Error::ProposerNotFound(p) }
}

pub open spec fn receives<Ctx: Context>(vs: Seq<SignedVote<Ctx>>) -> Seq<Label<Sh<Ctx>>> {
    vs.map_values(|v: SignedVote<Ctx>| Label::<Sh<Ctx>>::ReceiveVote(vote_v::<Ctx>(v.message)))
}

/// The messages an accepted input brings, each a rule.
pub open spec fn received<Ctx: Context>(msg: Input<Ctx>) -> Seq<Label<Sh<Ctx>>> {
    match msg {
        Input::Proposal(p, ok) => seq![Label::ReceiveProp(prop_v::<Ctx>(p.message), ok == Validity::Valid)],
        Input::Vote(v) => receives::<Ctx>(seq![v]),
        Input::CommitCertificate(x) => receives::<Ctx>(x.spec_votes()),
        Input::PolkaCertificate(x) => receives::<Ctx>(x.spec_votes()),
        _ => Seq::empty(),
    }
}

/// The same messages, as the network's.
pub open spec fn messages<Ctx: Context>(msg: Input<Ctx>) -> Seq<t::Msg<Sh<Ctx>>> {
    let votes = |vs: Seq<SignedVote<Ctx>>| vs.map_values(|v: SignedVote<Ctx>| t::Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v.message)));
    match msg {
        Input::Proposal(p, ok) => seq![t::Msg::Prop(prop_v::<Ctx>(p.message))],
        Input::Vote(v) => votes(seq![v]),
        Input::CommitCertificate(x) => votes(x.spec_votes()),
        Input::PolkaCertificate(x) => votes(x.spec_votes()),
        _ => Seq::empty(),
    }
}

/// The rule the host itself asks for, when the process is where the rule applies.
pub open spec fn asked_for<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> Seq<Label<Sh<Ctx>>> {
    let rs = d.round_state;
    match msg {
        Input::NewRound(_, _, p) => if member(d.me().vals, p) { seq![Label::StartRound] } else { Seq::empty() },
        Input::ProposeValue(r, v) => if d.live() && rs.step == Step::Propose && r == rs.round { seq![Label::ProposeValue(v)] } else { Seq::empty() },
        Input::TimeoutElapsed(x) => if !(d.live() && x.round == rs.round) { Seq::empty() } else {
            match x.kind {
                TimeoutKind::Propose => if rs.step == Step::Propose { seq![Label::TimeoutPropose] } else { Seq::empty() },
                TimeoutKind::Prevote => if rs.step == Step::Prevote { seq![Label::TimeoutPrevote] } else { Seq::empty() },
                TimeoutKind::Precommit => if rs.step != Step::Commit { seq![Label::TimeoutPrecommit] } else { Seq::empty() },
                _ => Seq::empty(),
            }
        },
        Input::SyncDecision(p) => if d.live() && rs.step != Step::Commit { seq![Label::DecideFromPeer(prop_v::<Ctx>(p))] } else { Seq::empty() },
        _ => Seq::empty(),
    }
}

/// The rule rests on what was received: neither the host asks for it, nor is it a message's arrival.
pub open spec fn by_evidence<D: Dom>(l: Label<D>) -> bool {
    match l {
        Label::PrevoteFresh(_, _) | Label::PrevoteAgain(_, _) | Label::AnyPrevotes | Label::PolkaForValue(_) | Label::PolkaForNil
        | Label::AnyPrecommits | Label::Decide(_) | Label::SkipTo(_) => true,
        _ => false,
    }
}

/// The stored votes after a certificate's: they replace the ones they contradict.
pub open spec fn pour<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>) -> Seq<SignedVote<Ctx>>
    decreases vs.len(),
{
    if vs.len() == 0 { kv } else {
        let k = pour::<Ctx>(vals, kv, vs.drop_last());
        if member(vals, vs.last().message.validator_address) { added::<Ctx>(k, vs.last(), true) } else { k }
    }
}

/// The evidence kept against `a` after a certificate's votes.
pub open spec fn pour_pairs<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, ps: Seq<DoubleVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, a: Ctx::Address) -> Seq<DoubleVote<Ctx>>
    decreases vs.len(),
{
    if vs.len() == 0 { ps } else {
        let k = pour::<Ctx>(vals, kv, vs.drop_last());
        let p = pour_pairs::<Ctx>(vals, kv, ps, vs.drop_last(), a);
        let v = vs.last();
        if v.message.validator_address == a && member(vals, a) && conflicts::<Ctx>(k, v) { with_pair(p, k[idx::<Ctx>(k, v.message.typ, a)], v) } else { p }
    }
}

/// The certificate is made of the prevotes for `id` among the votes stored.
pub open spec fn polka_made<Ctx: Context>(c: PolkaCertificate<Ctx>, kv: Seq<SignedVote<Ctx>>, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>) -> bool {
    &&& c.height == h && c.round == r && NilOrVal::Val(c.value_id) == id
    &&& c.polka_signatures@ == kv.filter(says::<Ctx>(VoteType::Prevote, h, r, id)).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v))
}

/// The first of a certificate's votes with which two thirds have prevoted for its value, and the votes stored by then.
pub open spec fn completes<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>) -> Option<(SignedVote<Ctx>, Seq<SignedVote<Ctx>>)>
    decreases vs.len(),
{
    if vs.len() == 0 { None } else {
        match completes::<Ctx>(vals, kv, vs.drop_last()) {
            Some(x) => Some(x),
            None => {
                let v = vs.last();
                let k = pour::<Ctx>(vals, kv, vs);
                if member(vals, v.message.validator_address) && v.message.typ == VoteType::Prevote && v.message.value is Val
                    && two_thirds(vals, tally::<Ctx>(vals, k, VoteType::Prevote, v.message.value)) { Some((v, k)) } else { None }
            },
        }
    }
}

/// The polka certificate kept for a round after a certificate's votes: the one there was, or one for the value that they complete.
pub open spec fn polka_poured<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, r: Round, vs: Seq<SignedVote<Ctx>>, c0: Option<PolkaCertificate<Ctx>>, c1: Option<PolkaCertificate<Ctx>>) -> bool {
    if c0 is Some { c1 == c0 } else {
        match completes::<Ctx>(vals, kv, vs) {
            Some((v, k)) => c1 matches Some(c) && polka_made::<Ctx>(c, k, v.message.height, r, v.message.value),
            None => c1 is None,
        }
    }
}

/// The keeper after a certificate's votes.
pub open spec fn poured<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>) -> bool {
    &&& vk1.wf() && vk1.validator_set == vk0.validator_set && vk1.threshold_params == vk0.threshold_params
    &&& forall|q: Round| #[trigger] vk1.kv(q) == (if q == r { pour::<Ctx>(vk0.vals(), vk0.kv(r), vs) } else { vk0.kv(q) })
    &&& forall|a: Ctx::Address| #[trigger] vk1.evidence.pairs(a) == pour_pairs::<Ctx>(vk0.vals(), vk0.kv(r), vk0.evidence.pairs(a), vs, a)
    &&& forall|q: Round| q != r ==> #[trigger] vk1.polka(q) == vk0.polka(q)
    &&& polka_poured::<Ctx>(vk0.vals(), vk0.kv(r), r, vs, vk0.polka(r), vk1.polka(r))
}

/// A certificate's votes bring the keeper to tell `o` of their round: one of them says it, in a driver at round `now`, once it is stored.
pub open spec fn pour_said<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, now: Round, o: VKOutput<ValueId<Ctx>>) -> bool
    decreases vs.len(),
{
    if vs.len() == 0 { false } else {
        ||| pour_said::<Ctx>(vals, kv, vs.drop_last(), now, o)
        ||| member(vals, vs.last().message.validator_address) && says_of::<Ctx>(vals, pour::<Ctx>(vals, kv, vs), vs.last(), now) == Some(o)
    }
}

/// What the keeper has told after a certificate's votes: what it had, and what each of them says. The driver does not act on these answers but on the
/// certificate; that they count as told is why a later vote does not bring them up again.
pub open spec fn poured_told<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, now: Round) -> bool {
    forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) == (vk0.said(q, o) || (q == r && pour_said::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o)))
}

/// The proposal keeper after a proposal: what is stored, and the evidence kept.
pub open spec fn proposal_kept<Ctx: Context>(pk0: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, p: SignedProposal<Ctx>, ok: Validity) -> bool {
    let r = p.message.round;
    &&& pk1.wf()
    &&& pk1.props(r) == stored::<Ctx>(pk0.props(r), p, ok)
    &&& forall|q: Round| q != r ==> #[trigger] pk1.props(q) == pk0.props(q)
    &&& match stored_result::<Ctx>(pk0.props(r), p, ok) {
        StoreProposalResult::Stored => pk1.evidence == pk0.evidence,
        StoreProposalResult::Equivocation { existing, conflicting } => exists|b: bool| evidence_added::<Ctx>(pk0.evidence, pk1.evidence, existing, conflicting, b),
    }
}

/// What the keepers hold after an accepted input.
pub open spec fn kept<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>) -> bool {
    let (vk0, vk1) = (d0.vote_keeper, d1.vote_keeper);
    &&& match msg {
        Input::Proposal(p, ok) => proposal_kept::<Ctx>(d0.proposal_keeper, d1.proposal_keeper, p, ok),
        _ => d1.proposal_keeper == d0.proposal_keeper,
    }
    &&& match msg {
        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),
        Input::CommitCertificate(x) => {
            &&& poured::<Ctx>(vk0, vk1, x.round, x.spec_votes())
            &&& poured_told::<Ctx>(vk0, vk1, x.round, x.spec_votes(), d0.round_state.round)
            &&& forall|r: Round| #[trigger] vk1.commit_certificates.spec_get(r) == (if r == x.round { Some(x) } else { vk0.commit_certificates.spec_get(r) })
        },
        Input::PolkaCertificate(x) => {
            &&& poured::<Ctx>(vk0, vk1, x.round, x.spec_votes())
            &&& poured_told::<Ctx>(vk0, vk1, x.round, x.spec_votes(), d0.round_state.round)
            &&& vk1.commit_certificates == vk0.commit_certificates
        },
        _ => vk1 == vk0,
    }
}

/// Whether a stored vote belongs in a round certificate of this kind.
pub open spec fn belongs<Ctx: Context>(ty: RoundCertificateType, v: SignedVote<Ctx>) -> bool {
    ty == RoundCertificateType::Precommit ==> v.message.typ == VoteType::Precommit
}

/// A round certificate made of the votes stored for round `r`: each signature is a stored vote's own, no validator signs twice,
/// and no validator with such a vote is left out.
pub open spec fn of_votes<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, kv: Seq<SignedVote<Ctx>>) -> bool {
    e matches Some(y) && {
        let gs = y.certificate.round_signatures@;
        &&& y.enter_round == enter && y.certificate.height == h && y.certificate.round == r && y.certificate.cert_type == ty
        &&& forall|i: int| 0 <= i < gs.len() ==> exists|j: int| 0 <= j < kv.len() && #[trigger] gs[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j])
        &&& forall|i: int, j: int| 0 <= i < j < gs.len() ==> (#[trigger] gs[i]).address != (#[trigger] gs[j]).address
        &&& forall|j: int| 0 <= j < kv.len() && belongs::<Ctx>(ty, #[trigger] kv[j]) ==> round_signers::<Ctx>(y.certificate)(kv[j].message.validator_address)
    }
}

/// A round certificate with the signatures of a commit certificate.
pub open spec fn from_commit<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, x: ExtendedCommitCertificate<Ctx>, ty: RoundCertificateType, enter: Round) -> bool {
    &&& e matches Some(y)
    &&& y.enter_round == enter && y.certificate.height == x.height && y.certificate.round == x.round && y.certificate.cert_type == ty
    &&& y.certificate.round_signatures@ == commit_sigs::<Ctx>(x)
}

/// A round certificate with the signatures of a polka certificate, for its round.
pub open spec fn from_polka<Ctx: Context>(e: Option<EnterRoundCertificate<Ctx>>, x: PolkaCertificate<Ctx>) -> bool {
    &&& e matches Some(y)
    &&& y.enter_round == x.round && y.certificate.height == x.height && y.certificate.round == x.round && y.certificate.cert_type == RoundCertificateType::Skip
    &&& y.certificate.round_signatures@ == polka_sigs::<Ctx>(x)
}

/// The signatures a round certificate keeps of a commit certificate.
pub open spec fn commit_sigs<Ctx: Context>(x: ExtendedCommitCertificate<Ctx>) -> Seq<RoundSignature<Ctx>> {
    x.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: s.signature })
}

/// The signatures a round certificate keeps of a polka certificate.
pub open spec fn polka_sigs<Ctx: Context>(x: PolkaCertificate<Ctx>) -> Seq<RoundSignature<Ctx>> {
    x.polka_signatures@.map_values(|s: PolkaSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Prevote, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: s.signature })
}

/// The round certificate after an input: which inputs replace it, and by what.
/// - a certificate for a later round leaves its own signatures;
/// - a vote after which the keeper calls for a later round leaves the votes stored for that round, and one that completes two
///   thirds of any precommits of the driver's round leaves those precommits;
/// - the precommit timer, when it ends the round and no certificate for the next one is held, leaves the stored precommits if they
///   are two thirds, and else the stored commit certificate's, if there is one.
pub open spec fn stamped<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>) -> bool {
    let (c0, c1) = (d0.round_certificate, d1.round_certificate);
    let (vk0, vk1) = (d0.vote_keeper, d1.vote_keeper);
    let (h, r) = (d0.round_state.height, d0.round_state.round);
    match msg {
        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| #[trigger] vote_applied::<Ctx>(vk0, vk1, v, r, false, o) && {
            let q = v.message.round;
            match o {
                Some(VKOutput::PrecommitAny) if q == r => of_votes::<Ctx>(c1, h, after(r), r, RoundCertificateType::Precommit, vk1.kv(r)),
                Some(VKOutput::SkipRound(_)) => of_votes::<Ctx>(c1, h, q, q, RoundCertificateType::Skip, vk1.kv(q)),
                Some(VKOutput::PrecommitValue(_)) if rv(q) > rv(r) => of_votes::<Ctx>(c1, h, q, q, RoundCertificateType::Skip, vk1.kv(q)),
                _ => c1 == c0,
            }
        },
        Input::CommitCertificate(x) => if rv(x.round) > rv(r) { from_commit::<Ctx>(c1, x, RoundCertificateType::Skip, x.round) } else { c1 == c0 },
        Input::PolkaCertificate(x) => if rv(x.round) > rv(r) { from_polka::<Ctx>(c1, x) } else { c1 == c0 },
        Input::TimeoutElapsed(x) =>
            if x.kind == TimeoutKind::Precommit && x.round == r && d0.live() && d0.round_state.step != Step::Commit && !(c0 matches Some(e) && e.enter_round == after(r)) {
                if reached_any::<Ctx>(vk0, r, VoteType::Precommit) { of_votes::<Ctx>(c1, h, after(r), r, RoundCertificateType::Precommit, vk0.kv(r)) }
                else {
                    match vk0.commit_certificates.spec_get(r) { Some(y) => from_commit::<Ctx>(c1, y, RoundCertificateType::Precommit, after(r)), None => c1 == c0 }
                }
            } else { c1 == c0 },
        _ => c1 == c0,
    }
}

/// The proposal can be voted on in this round: it is for a fresh value (L22), or two thirds have prevoted for its value in the
/// earlier round it names (L28).
pub open spec fn ready_for_vote<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>) -> bool {
    p.pol_round == Round::Nil || has_previous::<Ctx>(vk, rs, p)
}

/// Two thirds of any precommits that are complete with this call leave the driver with its timer started (L47), unless it has
/// decided or left the round. The host may not have started the round yet.
pub open spec fn timely<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>) -> bool {
    let r = d0.round_state.round;
    d1.round_state.round == r && d1.round_state.step != Step::Commit && !reached_any::<Ctx>(d0.vote_keeper, r, VoteType::Precommit) && reached_any::<Ctx>(d1.vote_keeper, r, VoteType::Precommit)
        ==> d1.round_state.scheduled_timeouts.has(TimeoutKind::Precommit)
}

/// A proposal for the driver's round that can be voted on does not leave it at the propose step (L22, L28), whatever proposals
/// for the round came before.
pub open spec fn heeded<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>) -> bool {
    match msg {
        Input::Proposal(p, _) => p.message.round == d0.round_state.round && d0.round_state.step == Step::Propose && ready_for_vote::<Ctx>(d0.vote_keeper, d0.round_state, p.message)
            ==> d1.round_state.step != Step::Propose,
        _ => true,
    }
}

/// Of the rules that apply after the call, each applied before it too, and none that asks for a step or a value of the present round is of a step or a
/// round that began in it. For logs without two quorums in one round.
pub open spec fn leaves<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>) -> bool {
    d1.live() && no_split::<Sh<Ctx>>(d1.me(), d1.st()) ==> settled_but::<Ctx>(d1.vote_keeper, d1.proposal_keeper, d1.round_state, ISet::empty(), Some(d0.past()))
}

/// What the input makes possible is done within the call, whatever the host and the other validators did before.
pub open spec fn prompt<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>) -> bool {
    let rs1 = d1.round_state;
    &&& leaves::<Ctx>(d0, d1)
    &&& d0.live() ==> timely::<Ctx>(d0, d1) && heeded::<Ctx>(d0, msg, d1)
    // a round that begins with a proposal that can be voted on does not stay at the propose step
    &&& msg is NewRound && d1.live() && rs1.step == Step::Propose ==>
            forall|i: int| 0 <= i < d1.proposal_keeper.props(rs1.round).len() ==> !ready_for_vote::<Ctx>(d1.vote_keeper, rs1, (#[trigger] d1.proposal_keeper.props(rs1.round)[i]).0.message)
}

/// A round certificate only gives way to one for a round later than the driver's.
pub open spec fn restamped<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>) -> bool {
    d1.round_certificate == d0.round_certificate || (d1.round_certificate matches Some(e) && rv(e.enter_round) > rv(d0.round_state.round))
}

/// Entering a round leaves the certificate that justifies it.
pub open spec fn passport<Ctx: Context>(d0: Driver<Ctx>, new: Seq<Label<Sh<Ctx>>>, d1: Driver<Ctx>) -> bool {
    &&& restamped::<Ctx>(d0, d1)
    &&& forall|q: int| #[trigger] new.contains(Label::<Sh<Ctx>>::SkipTo(q)) ==> (d1.round_certificate matches Some(e) && rv(e.enter_round) == q)
    // a precommit timer that a quorum of precommits started
    &&& new.contains(Label::<Sh<Ctx>>::TimeoutPrecommit)
        && (reached_any::<Ctx>(d0.vote_keeper, d0.round_state.round, VoteType::Precommit) || d0.vote_keeper.commit_certificates.spec_get(d0.round_state.round) is Some)
        ==> (d1.round_certificate matches Some(e) && rv(e.enter_round) == rv(d0.round_state.round) + 1)
}

/// What stays, whatever the input.
pub open spec fn stays<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>) -> bool {
    &&& d1.me() == d0.me()
    &&& d0.log@@.is_prefix_of(d1.log@@)
    &&& more::<Sh<Ctx>>(d0.st(), d1.st())
    &&& keeps::<Sh<Ctx>>(d0.st(), d1.st())
    &&& d1.validator_set == d0.validator_set && d1.threshold_params == d0.threshold_params && d1.ctx == d0.ctx && d1.address == d0.address
}

/// The rule that a state machine's input stands for.
pub open spec fn stands_for<Ctx: Context>(l: Label<Sh<Ctx>>, d: Due<Ctx>, peer: bool) -> bool {
    match d.1 {
        // which proposal it is, this input does not say
        RoundInput::InvalidProposal => l matches Label::PrevoteFresh(_, ok) && !ok,
        _ => l == rule_of::<Ctx>(arbitrary(), arbitrary(), d, peer),
    }
}

/// With a proposer `who`, the first of the `rules` is that of the input that the call amounts to, if this one does anything where the
/// process is.
#[verifier::opaque]
pub open spec fn led<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, live: bool, who: Option<Ctx::Address>, rules: Seq<Label<Sh<Ctx>>>) -> bool {
    let rs = told::<Ctx>(d0, msg);
    live ==> (amounts_to::<Ctx>(d0, msg) matches Some(d) ==>
        (acts::<Ctx>(rs, next_of::<Ctx>(rs, d0.address, who->Some_0, d.0, d.1)) ==> rules.len() > 0 && stands_for::<Ctx>(rules[0], d, msg is SyncDecision)))
}

/// The rules an input makes the driver follow, as `applied`: what it brings, what the host asks for, and what follows
/// from all that was received.
pub open spec fn new_rules<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>, more: Seq<Label<Sh<Ctx>>>) -> bool {
    &&& d1.followed() == d0.followed() + received::<Ctx>(msg) + asked_for::<Ctx>(d0, msg) + more
    &&& forall|i: int| 0 <= i < more.len() ==> by_evidence::<Sh<Ctx>>(#[trigger] more[i])
    &&& d1.heard() == d0.heard() + messages::<Ctx>(msg)
    &&& passport::<Ctx>(d0, asked_for::<Ctx>(d0, msg) + more, d1)
    &&& led::<Ctx>(d0, msg, d1.live(), d1.proposer, asked_for::<Ctx>(d0, msg) + more)
}

/// The proposer the driver has after an input.
pub open spec fn proposer_after<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> Option<Ctx::Address> {
    match msg { Input::NewRound(_, _, p) => Some(p), _ => d.proposer }
}

/// The last vote of kind `k` among the outputs, or `last` if there is none.
pub open spec fn last_cast<Ctx: Context>(last: Option<Vote<Ctx>>, os: Seq<Output<Ctx>>, k: VoteType) -> Option<Vote<Ctx>>
    decreases os.len(),
{
    if os.len() == 0 { last } else {
        match os.last() { Output::Vote(v) if v.typ == k => Some(v), _ => last_cast::<Ctx>(last, os.drop_last(), k) }
    }
}

/// The driver remembers the last votes it handed out.
pub open spec fn remembers<Ctx: Context>(d0: Driver<Ctx>, os: Seq<Output<Ctx>>, d1: Driver<Ctx>) -> bool {
    &&& d1.last_prevote == last_cast::<Ctx>(d0.last_prevote, os, VoteType::Prevote)
    &&& d1.last_precommit == last_cast::<Ctx>(d0.last_precommit, os, VoteType::Precommit)
}

/// The state machine's input that a word of the host's stands for.
pub open spec fn host_due<Ctx: Context>(m: Input<Ctx>) -> Option<Due<Ctx>> {
    match m {
        Input::ProposeValue(r, v) => Some((r, RoundInput::ProposeValue(v))),
        Input::TimeoutElapsed(x) => match x.kind {
            TimeoutKind::Propose => Some((x.round, RoundInput::TimeoutPropose)),
            TimeoutKind::Prevote => Some((x.round, RoundInput::TimeoutPrevote)),
            TimeoutKind::Precommit => Some((x.round, RoundInput::TimeoutPrecommit)),
            _ => None,
        },
        Input::SyncDecision(p) => Some((p.round, RoundInput::ProposalAndPrecommitValue(p))),
        _ => None,
    }
}

/// The state machine's input that an accepted input amounts to, if any: the table at the top of driver/mux.rs.
/// The tally uses the votes before this input and the vote it supplies.
#[verifier::opaque]
pub open spec fn amounts_to<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>) -> Option<Due<Ctx>> {
    let (vk, pk, rs) = (d0.vote_keeper, d0.proposal_keeper, d0.round_state);
    match msg {
        Input::NewRound(_, r, _) => Some((r, RoundInput::NewRound(r))),
        Input::Proposal(p, ok) => match mux_prop::<Ctx>(vk, rs, p.message, ok) { Some(x) => Some((p.message.round, x)), None => None },
        Input::Vote(v) => match answer::<Ctx>(vk, v, rs.round, false) { Some(o) => Some(mux_threshold::<Ctx>(pk, rs, o, v.message.round)), None => None },
        Input::CommitCertificate(x) => Some((x.round, mux_commit::<Ctx>(pk, rs, x.round, x.value_id))),
        Input::PolkaCertificate(x) => mux_polka::<Ctx>(pk, rs, x.round, x.value_id),
        _ => host_due::<Ctx>(msg),
    }
}

/// The round state once the driver was told of a round, before any rule.
pub open spec fn told<Ctx: Context>(d: Driver<Ctx>, msg: Input<Ctx>) -> RoundState<Ctx> {
    match msg { Input::NewRound(_, r, _) => RoundState::<Ctx> { round: r, ..d.round_state }, _ => d.round_state }
}

/// What one call of `process` does.
pub open spec fn processed<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>) -> bool {
    match refusal::<Ctx>(d0, msg) {
        Some(e) => r == Err::<Vec<Output<Ctx>>, Error<Ctx>>(e) && d1 == d0,
        None => {
            &&& position::<Ctx>(d1.round_state) == target::<Ctx>(d0, msg, d1)
            &&& stays::<Ctx>(d0, d1) && kept::<Ctx>(d0, msg, d1)
            &&& d1.proposer == proposer_after::<Ctx>(d0, msg)
            &&& d1.orderly@ == (d0.orderly@ && in_order::<Ctx>(d0, msg))
            &&& exists|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, msg, d1, more)
            &&& stamped::<Ctx>(d0, msg, d1) && prompt::<Ctx>(d0, msg, d1)
            // the outputs returned are all that the new rules hand out, in order
            &&& match r {
                Ok(v) => remembers::<Ctx>(d0, v@, d1) && exists|xs: Seq<t::Out<Sh<Ctx>>>| d1.handed() == d0.handed() + xs && #[trigger] exactly::<Ctx>(d0.round_state.height, v@, xs),
                Err(e) => e == no_proposer::<Ctx>(d1) && remembers::<Ctx>(d0, Seq::empty(), d1),
            }
            // it fails if there is something for the state machine and the round has no proposer
            &&& r is Err == (!d1.live() && amounts_to::<Ctx>(d0, msg) is Some)
            &&& !d1.live() ==> idle::<Ctx>(d0, msg, d1)
        },
    }
}

/// Without a proposer the input is stored, and no rule is followed.
pub open spec fn idle<Ctx: Context>(d0: Driver<Ctx>, msg: Input<Ctx>, d1: Driver<Ctx>) -> bool {
    d1.round_state == told::<Ctx>(d0, msg) && d1.handed() == d0.handed() && d1.followed() == d0.followed() + received::<Ctx>(msg)
}

// The calls about evidence. Each changes the kept evidence and nothing else.

/// The vote is compared with the stored ones: a new conflict is returned, and kept while there is room.
pub open spec fn vote_compared<Ctx: Context>(d0: Driver<Ctx>, vote: SignedVote<Ctx>, d1: Driver<Ctx>, r: Option<DoubleVote<Ctx>>) -> bool {
    let a = vote.message.validator_address;
    let kv = d0.vote_keeper.kv(vote.message.round);
    let ps = d0.vote_keeper.evidence.pairs(a);
    let new = conflicts::<Ctx>(kv, vote) && !in_pairs(ps, vote) && ps.len() < MAX_EVIDENCE_PER_VALIDATOR;
    &&& d1 == (Driver::<Ctx> { vote_keeper: VoteKeeper::<Ctx> { evidence: d1.vote_keeper.evidence, ..d0.vote_keeper }, ..d0 })
    &&& r == (if new { Some((kv[idx::<Ctx>(kv, vote.message.typ, a)], vote)) } else { None })
    &&& d1.vote_keeper.evidence.pairs(a) == (if new { ps.push(r->Some_0) } else { ps })
    &&& forall|b: Ctx::Address| b != a ==> #[trigger] d1.vote_keeper.evidence.pairs(b) == d0.vote_keeper.evidence.pairs(b)
}

pub open spec fn proposals_recorded<Ctx: Context>(d0: Driver<Ctx>, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>, d1: Driver<Ctx>, r: bool) -> bool {
    &&& d1 == (Driver::<Ctx> { proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
    &&& evidence_added::<Ctx>(d0.proposal_keeper.evidence, d1.proposal_keeper.evidence, existing, conflicting, r)
}

/// All the evidence is handed over, and none is kept.
pub open spec fn vote_evidence_taken<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, r: VoteEvidenceMap<Ctx>) -> bool {
    &&& d1 == (Driver::<Ctx> { vote_keeper: VoteKeeper::<Ctx> { evidence: d1.vote_keeper.evidence, ..d0.vote_keeper }, ..d0 })
    &&& r == d0.vote_keeper.evidence
    &&& forall|a: Ctx::Address| (#[trigger] d1.vote_keeper.evidence.pairs(a)).len() == 0
}

pub open spec fn proposal_evidence_taken<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, r: ProposalEvidenceMap<Ctx>) -> bool {
    &&& d1 == (Driver::<Ctx> { proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
    &&& r == d0.proposal_keeper.evidence
    &&& forall|a: Ctx::Address| (#[trigger] d1.proposal_keeper.evidence.pairs(a)).len() == 0
}

// ---------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------

pub proof fn lemma_held_keepers<Ctx: Context>(d: Driver<Ctx>)
    requires d.held(),
    ensures d.keepers_ok(),
{
    assert forall|r: Round, i: int| 0 <= i < d.proposal_keeper.props(r).len() implies (#[trigger] d.proposal_keeper.props(r)[i]).0.message.height == d.round_state.height by {
        let x = d.proposal_keeper.props(r)[i];
        assert(prop_in::<Ctx>(d.me(), d.st(), x.0.message, x.1 == Validity::Valid));
    }
}

pub proof fn lemma_certificates_more<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    requires d0.certificates_held(), d1.vote_keeper.commit_certificates == d0.vote_keeper.commit_certificates, d1.me() == d0.me(), more::<Sh<Ctx>>(d0.st(), d1.st()),
    ensures d1.certificates_held(),
{
    let c = d0.me();
    assert forall|r: Round| (#[trigger] d1.vote_keeper.commit_certificates.spec_get(r)) is Some implies cert_votes_in::<Ctx>(c, d1.st(), d1.vote_keeper.commit_certificates.spec_get(r)->Some_0) by {
        let x = d0.vote_keeper.commit_certificates.spec_get(r)->Some_0;
        assert(cert_votes_in::<Ctx>(c, d0.st(), x));
        assert forall|i: int| 0 <= i < x.commit_signatures@.len() implies d1.st().votes.contains(n::mkvote::<Sh<Ctx>>(t::Kind::Precommit, c.height, rv(x.round), Some(x.value_id), (#[trigger] x.commit_signatures@[i]).address)) by {
            assert(d0.st().votes.contains(n::mkvote::<Sh<Ctx>>(t::Kind::Precommit, c.height, rv(x.round), Some(x.value_id), x.commit_signatures@[i].address)));
        }
    }
}

pub proof fn lemma_justifies_more<Ctx: Context>(c: Me<Sh<Ctx>>, s0: Node<Sh<Ctx>>, s: Node<Sh<Ctx>>, e: EnterRoundCertificate<Ctx>)
    requires justifies::<Ctx>(c, s0, e), more::<Sh<Ctx>>(s0, s),
    ensures justifies::<Ctx>(c, s, e),
{
    let x = e.certificate;
    assert forall|i: int| 0 <= i < x.round_signatures@.len() implies {
        let g = #[trigger] x.round_signatures@[i];
        &&& s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(g.vote_type), c.height, rv(x.round), idv(g.value_id), g.address))
        &&& x.cert_type == RoundCertificateType::Precommit ==> g.vote_type == VoteType::Precommit
    } by {
        let g = x.round_signatures@[i];
        assert(s0.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(g.vote_type), c.height, rv(x.round), idv(g.value_id), g.address)));
    }
}

/// What waits in a longer list waits.
pub proof fn lemma_settled_more<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, l2: Todo<Ctx>, z: Option<Past<Ctx>>)
    requires settled_but::<Ctx>(vk, pk, rs, l, z), forall|x: Due<Ctx>| #[trigger] l.contains(x) ==> l2.contains(x),
    ensures settled_but::<Ctx>(vk, pk, rs, l2, z),
{
    reveal(settled_but);
    assert(w_decide::<Ctx>(l) ==> w_decide::<Ctx>(l2));
    assert forall|r: Round| #[trigger] w_skip::<Ctx>(l, r) implies w_skip::<Ctx>(l2, r) by {}
    assert forall|id: ValueId<Ctx>| #[trigger] w_valid::<Ctx>(l, rs.round, id) implies w_valid::<Ctx>(l2, rs.round, id) by {}
}

/// With nothing received, nothing is left undone.
pub proof fn lemma_nothing_settled<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>, z: Option<Past<Ctx>>)
    requires nothing_yet::<Ctx>(vk, pk),
    ensures settled_but::<Ctx>(vk, pk, rs, l, z), spoken::<Ctx>(vk),
{
    reveal(settled_but);
    let vals = vk.vals();
    assert forall|r: Round| !#[trigger] busy::<Ctx>(vk, r) by {
        lemma_power_none(vals, seen::<Ctx>(vk.kv(r)));
        assert(!skips::<Ctx>(vals, vk.kv(r)));
    }
    assert forall|r: Round, k: VoteType| !#[trigger] reached_any::<Ctx>(vk, r, k) by {
        assert(vk.kv(r).len() == 0);
        lemma_power_none(vals, voted::<Ctx>(vk.kv(r), k));
    }
    assert forall|r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>| !#[trigger] reached::<Ctx>(vk, r, k, id) by {
        assert(vk.kv(r).len() == 0);
        lemma_power_none(vals, casts::<Ctx>(vk.kv(r), k, id));
    }
}

} // verus!
