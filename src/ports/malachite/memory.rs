//! What a machine keeps of what it was given: the converse of `shown`.
//!
//! The votes that a driver holds for a round are the votes of the inputs, stored one after the other as they came, and so are its proposals and its
//! commit certificates: a function of `given@@` alone, so no call can lose one that was stored, or make one up, or tell the inputs apart by anything else. Not
//! all is stored: a validator's second, different vote only with a certificate, in place of the first, and only the last commit certificate of a round. The rest
//! of what it keeps only grows: a polka certificate stays, what the keeper has told stays told, and evidence, three pairs a validator, until the host takes it.
use vstd::prelude::*;
use super::types::*;
use super::view::*;
use super::votekeeper::keeper::{Output as VKOutput, answer, output_of, threshold_of, skips};
use super::driver::model::{Due, pid};
use super::state_machine::state::Step;
use super::state_machine::input::Input as RoundInput;
use super::reference::*;
use super::votekeeper::keeper::vote_applied;
use super::votekeeper::tally::*;
use super::votekeeper::evidence::with_pair;
use super::driver::input::Input;
use super::driver::output::Output;
use super::driver::error::Error;
use super::driver::driver::Driver;
use super::driver::proposal_keeper::*;
use super::driver::claims::*;
use super::machine::*;
use crate::protocol::Tendermint::node::Me;

verus! {

/// The votes of round `q` that the inputs `ms` bring to the process `c`: those of its height and of a validator, the first of each validator and kind,
/// but for what a certificate corrects.
pub open spec fn votes_of<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, q: Round) -> Seq<SignedVote<Ctx>>
    decreases ms.len(),
{
    if ms.len() == 0 { Seq::empty() } else {
        let kv = votes_of::<Ctx>(c, ms.drop_last(), q);
        match ms.last() {
            Input::Vote(v) => if v.message.height == c.height && v.message.round == q && member(c.vals, v.message.validator_address) { added::<Ctx>(kv, v, false) } else { kv },
            Input::CommitCertificate(x) => if x.height == c.height && x.round == q { pour::<Ctx>(c.vals, kv, x.spec_votes()) } else { kv },
            Input::PolkaCertificate(x) => if x.height == c.height && x.round == q { pour::<Ctx>(c.vals, kv, x.spec_votes()) } else { kv },
            _ => kv,
        }
    }
}

/// Candidate announcement for a standalone vote, before suppressing repeats.
/// For every possible current round, count from the given prefix and the new vote alone.
/// A conflicting standalone vote does not contribute. A future round can trigger a skip.
pub open spec fn signal<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, v: SignedVote<Ctx>, now: Round) -> Option<VKOutput<ValueId<Ctx>>> {
    let r = v.message.round;
    let prev = votes_of::<Ctx>(c, ms, r);
    if !eligible::<Ctx>(c, Input::Vote(v)) || conflicts::<Ctx>(prev, v) { None } else {
        let vs = added::<Ctx>(prev, v, false);
        let th = threshold_of::<Ctx>(c.vals, vs, v.message.typ, v.message.value);
        output_of(v.message.typ, th, if rv(now) < rv(r) && skips::<Ctx>(c.vals, vs) { Some(r) } else { None })
    }
}

/// All read-only tables used by the reference are computed from host inputs.
pub open spec fn tables<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>) -> Book<Ctx> {
    Book { vals: c.vals, votes: |q: Round| votes_of::<Ctx>(c, ms, q),
        props: |q: Round| proposals_of::<Ctx>(c, ms, q), commit: |q: Round| commit_of::<Ctx>(c, ms, q) }
}

#[verifier::reject_recursive_types(Ctx)]
pub struct History<Ctx: Context> {
    pub at: Position,
    pub proposer: Option<Ctx::Address>,
    pub announced: spec_fn(Round, VKOutput<ValueId<Ctx>>) -> bool,
}

/// Height and membership failures take precedence over missing proposers.
/// SyncDecision requires the latest certificate for its round.
pub open spec fn reject<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, m: Input<Ctx>) -> Option<Error<Ctx>> {
    let h = c.height;
    match m {
        Input::Proposal(p, _) if p.message.height != h => Some(Error::InvalidProposalHeight { proposal_height: p.message.height, consensus_height: h }),
        Input::Vote(v) if v.message.height != h => Some(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: h }),
        Input::Vote(v) if !member(c.vals, v.message.validator_address) => Some(Error::ValidatorNotFound(v.message.validator_address)),
        Input::CommitCertificate(x) if x.height != h => Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }),
        Input::PolkaCertificate(x) if x.height != h => Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }),
        Input::SyncDecision(p) if !(commit_of::<Ctx>(c, ms, p.round) matches Some(x) && x.value_id == pid::<Ctx>(p)) =>
            Some(Error::CertificateNotFound { round: p.round, value_id: pid::<Ctx>(p) }),
        _ => None,
    }
}

/// Include even the intermediate announcements while pouring a certificate.
/// For a standalone vote a repeat is already in the set.
pub open spec fn reports<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, now: Round, q: Round, o: VKOutput<ValueId<Ctx>>) -> bool {
    match m {
        Input::Vote(v) => q == v.message.round && signal::<Ctx>(c, ms, v, now) == Some(o),
        Input::CommitCertificate(x) => q == x.round && pour_said::<Ctx>(c.vals, votes_of::<Ctx>(c, ms, q), x.spec_votes(), now, o),
        Input::PolkaCertificate(x) => q == x.round && pour_said::<Ctx>(c.vals, votes_of::<Ctx>(c, ms, q), x.spec_votes(), now, o),
        _ => false,
    }
}

pub open spec fn unsaid<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, v: SignedVote<Ctx>, now: Round) -> Option<VKOutput<ValueId<Ctx>>> {
    match signal::<Ctx>(c, ms, v, now) {
        Some(o) if !(h.announced)(v.message.round, o) => Some(o),
        _ => None,
    }
}

/// The action selected for a non-refused input, before proposer lookup.
pub open spec fn select_action<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>) -> Option<Due<Ctx>> {
    let b = tables::<Ctx>(c, ms);
    match m {
        Input::NewRound(_, r, _) => Some((r, RoundInput::NewRound(r))),
        Input::Proposal(p, ok) => match ref_mux_prop::<Ctx>(b, h.at, p.message, ok) {
            Some(x) => Some((p.message.round, x)), None => None,
        },
        Input::Vote(v) => match unsaid::<Ctx>(c, ms, h, v, h.at.round) {
            Some(o) => Some(ref_mux_threshold::<Ctx>(b, h.at, o, v.message.round)), None => None,
        },
        Input::CommitCertificate(x) => Some((x.round, ref_mux_commit::<Ctx>(b, h.at, x.round, x.value_id))),
        Input::PolkaCertificate(x) => ref_mux_polka::<Ctx>(b, h.at, x.round, x.value_id),
        _ => host_due::<Ctx>(m),
    }
}

pub open spec fn named<Ctx: Context>(h: History<Ctx>, m: Input<Ctx>) -> Option<Ctx::Address> {
    match m { Input::NewRound(_, _, p) => Some(p), _ => h.proposer }
}

pub open spec fn where_told<Ctx: Context>(h: History<Ctx>, m: Input<Ctx>) -> Position {
    match m { Input::NewRound(_, r, _) => Position { round: r, ..h.at }, _ => h.at }
}

pub open spec fn available<Ctx: Context>(c: Me<Sh<Ctx>>, who: Option<Ctx::Address>) -> bool {
    who matches Some(p) && member(c.vals, p)
}

pub open spec fn predict_error<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>) -> Option<Error<Ctx>> {
    let who = named::<Ctx>(h, m);
    if reject::<Ctx>(c, ms, m) is Some { reject::<Ctx>(c, ms, m) }
    else if available::<Ctx>(c, who) || select_action::<Ctx>(c, ms, h, m) is None { None }
    else { Some(match who {
        None => Error::NoProposer(c.height, where_told::<Ctx>(h, m).round),
        Some(p) => Error::ProposerNotFound(p),
    }) }
}

pub open spec fn update_history<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, h: History<Ctx>, m: Input<Ctx>) -> History<Ctx> {
    if reject::<Ctx>(c, ms, m) is Some { h } else {
        let who = named::<Ctx>(h, m);
        let b = tables::<Ctx>(c, ms.push(m));
        let due = select_action::<Ctx>(c, ms, h, m);
        let w = starting::<Ctx>(b, where_told::<Ctx>(h, m), available::<Ctx>(c, who), due);
        History {
            at: finish::<Ctx>(b, w), proposer: who,
            announced: |q: Round, o: VKOutput<ValueId<Ctx>>| (h.announced)(q, o) || reports::<Ctx>(c, ms, m, h.at.round, q, o),
        }
    }
}

pub open spec fn history<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>) -> History<Ctx>
    decreases ms.len(),
{
    if ms.len() == 0 {
        History { at: Position { round: Round::Nil, step: Step::Unstarted, decided: false },
            proposer: None, announced: |q: Round, o: VKOutput<ValueId<Ctx>>| false }
    } else {
        update_history::<Ctx>(c, ms.drop_last(), history::<Ctx>(c, ms.drop_last()), ms.last())
    }
}

pub open spec fn matches_history<Ctx: Context>(a: Driver<Ctx>, h: History<Ctx>) -> bool {
    &&& position::<Ctx>(a.round_state) == h.at && a.proposer == h.proposer
    &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] a.vote_keeper.said(q, o) == (h.announced)(q, o)
}

/// Compare the actual call with predictions made solely from configuration
/// and the given prefix. No earlier driver answer is a reference input.
pub open spec fn counted<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, a: Driver<Ctx>, k: Call<Ctx>) -> bool {
    let h = history::<Ctx>(c, ms);
    &&& matches_history::<Ctx>(a, h)
    &&& match k {
        Call::Process(m, result) => {
            &&& refusal::<Ctx>(a, m) == reject::<Ctx>(c, ms, m)
            &&& (match result { Err(e) => Some(e), Ok(_) => None }) == predict_error::<Ctx>(c, ms, h, m)
            &&& reject::<Ctx>(c, ms, m) is None ==> amounts_to::<Ctx>(a, m) == select_action::<Ctx>(c, ms, h, m)
            &&& m matches Input::Vote(v) ==> {
                &&& refusal::<Ctx>(a, m) is None == eligible::<Ctx>(c, m)
                &&& eligible::<Ctx>(c, m) ==> forall|q: Round| #[trigger] answer::<Ctx>(a.vote_keeper, v, q, false) == unsaid::<Ctx>(c, ms, h, v, q)
            }
        },
        _ => true,
    }
}

/// For every call use the matching prefix of the host input record, including refused inputs.
/// Evidence calls do not consume a process input.
pub open spec fn counted_from_inputs<Ctx: Context>(m: Machine<Ctx>) -> bool {
    let r = m.run@;
    forall|x: int| 0 <= x < r.calls.len() ==> counted_prefix::<Ctx>(m, x, #[trigger] r.calls[x])
}

pub open spec fn counted_prefix<Ctx: Context>(m: Machine<Ctx>, x: int, k: Call<Ctx>) -> bool {
    let r = m.run@;
    let ms = inputs::<Ctx>(r.calls.take(x));
    &&& ms.len() <= m.given@@.len()
    &&& ms == m.given@@.take(ms.len() as int)
    &&& counted::<Ctx>(r.at[0].me(), m.given@@.take(ms.len() as int), r.at[x], k)
}

/// The proposals of round `q` that they bring, each with its validity.
pub open spec fn proposals_of<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, q: Round) -> Props<Ctx>
    decreases ms.len(),
{
    if ms.len() == 0 { Seq::empty() } else {
        let ps = proposals_of::<Ctx>(c, ms.drop_last(), q);
        match ms.last() {
            Input::Proposal(p, ok) => if p.message.height == c.height && p.message.round == q { stored::<Ctx>(ps, p, ok) } else { ps },
            _ => ps,
        }
    }
}

/// The last commit certificate for round `q` among them.
pub open spec fn commit_of<Ctx: Context>(c: Me<Sh<Ctx>>, ms: Seq<Input<Ctx>>, q: Round) -> Option<ExtendedCommitCertificate<Ctx>>
    decreases ms.len(),
{
    if ms.len() == 0 { None } else {
        match ms.last() {
            Input::CommitCertificate(x) => if x.height == c.height && x.round == q { Some(x) } else { commit_of::<Ctx>(c, ms.drop_last(), q) },
            _ => commit_of::<Ctx>(c, ms.drop_last(), q),
        }
    }
}

/// The driver holds what the inputs brought.
pub open spec fn holds_given<Ctx: Context>(d: Driver<Ctx>, ms: Seq<Input<Ctx>>) -> bool {
    &&& forall|q: Round| #[trigger] d.vote_keeper.kv(q) == votes_of::<Ctx>(d.me(), ms, q)
    &&& forall|q: Round| #[trigger] d.proposal_keeper.props(q) == proposals_of::<Ctx>(d.me(), ms, q)
    &&& forall|q: Round| #[trigger] d.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(d.me(), ms, q)
}

/// What the call `k` leaves as it is, or adds to.
pub open spec fn remembers_all<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>) -> bool {
    &&& forall|q: Round| (#[trigger] a.vote_keeper.polka(q)) is Some ==> b.vote_keeper.polka(q) == a.vote_keeper.polka(q)
    &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] a.vote_keeper.said(q, o) ==> b.vote_keeper.said(q, o)
    &&& !(k is TakeVoteEvidence) ==> forall|x: Ctx::Address| (#[trigger] a.vote_keeper.evidence.pairs(x)).is_prefix_of(b.vote_keeper.evidence.pairs(x))
    &&& !(k is TakeProposalEvidence) ==> forall|x: Ctx::Address| (#[trigger] a.proposal_keeper.evidence.pairs(x)).is_prefix_of(b.proposal_keeper.evidence.pairs(x))
}

/// The machine has forgotten nothing that is to be stored: it holds the first votes, the proposals and the last commit certificates that it was given (`holds_given`), and
/// from one call to the next what it made of them.
pub open spec fn forgets_nothing<Ctx: Context>(m: Machine<Ctx>) -> bool {
    &&& counted_from_inputs::<Ctx>(m)
    &&& matches_history::<Ctx>(m.driver, history::<Ctx>(m.run@.at[0].me(), m.given@@))
    &&& holds_given::<Ctx>(m.driver, m.given@@)
    &&& forall|x: int| 0 <= x < m.run@.calls.len() ==> remembers_all::<Ctx>(m.run@.at[x], #[trigger] m.run@.calls[x], m.run@.at[x + 1])
}

/// One more input.
proof fn lemma_given_one<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>, b: Driver<Ctx>, ms: Seq<Input<Ctx>>)
    requires did::<Ctx>(a, Call::Process(m, r), b), holds_given::<Ctx>(a, ms),
    ensures holds_given::<Ctx>(b, ms.push(m)), b.me() == a.me(),
{
    hide(added);
    hide(stored);
    let ms1 = ms.push(m);
    let c = a.me();
    assert(ms1.drop_last() =~= ms && ms1.last() == m);
    assert(c.height == a.round_state.height && c.vals == a.vote_keeper.vals());
    assert(b.me() == c);
    if refusal::<Ctx>(a, m) is None { assert(kept::<Ctx>(a, m, b)); } else { assert(b == a); }
    assert forall|q: Round| #[trigger] b.vote_keeper.kv(q) == votes_of::<Ctx>(c, ms1, q) by { assert(a.vote_keeper.kv(q) == votes_of::<Ctx>(c, ms, q)); }
    assert forall|q: Round| #[trigger] b.proposal_keeper.props(q) == proposals_of::<Ctx>(c, ms1, q) by { assert(a.proposal_keeper.props(q) == proposals_of::<Ctx>(c, ms, q)); }
    assert forall|q: Round| #[trigger] b.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(c, ms1, q) by {
        assert(a.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(c, ms, q));
    }
}

/// A call about evidence touches neither.
proof fn lemma_given_none<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>, ms: Seq<Input<Ctx>>)
    requires did::<Ctx>(a, k, b), !(k is Process), holds_given::<Ctx>(a, ms),
    ensures holds_given::<Ctx>(b, ms), b.me() == a.me(),
{
    assert(b.me() == a.me());
    assert forall|q: Round| #[trigger] b.vote_keeper.kv(q) == votes_of::<Ctx>(b.me(), ms, q) by { assert(a.vote_keeper.kv(q) == votes_of::<Ctx>(a.me(), ms, q)); }
    assert forall|q: Round| #[trigger] b.proposal_keeper.props(q) == proposals_of::<Ctx>(b.me(), ms, q) by { assert(a.proposal_keeper.props(q) == proposals_of::<Ctx>(a.me(), ms, q)); }
    assert forall|q: Round| #[trigger] b.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(b.me(), ms, q) by {
        assert(a.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(a.me(), ms, q));
    }
}

proof fn lemma_holds_given<Ctx: Context>(m: Machine<Ctx>, n: int)
    requires m.ok(), 0 <= n < m.run@.at.len(),
    ensures holds_given::<Ctx>(m.run@.at[n], inputs::<Ctx>(m.run@.calls.take(n))), m.run@.at[n].me() == m.run@.at[0].me(),
    decreases n,
{
    hide(did);
    let r = m.run@;
    let ks = r.calls.take(n);
    if n > 0 {
        let k = r.calls[n - 1];
        lemma_holds_given::<Ctx>(m, n - 1);
        assert(did::<Ctx>(r.at[n - 1], r.calls[n - 1], r.at[n - 1 + 1]));
        assert(ks.drop_last() =~= r.calls.take(n - 1) && ks.last() == k);
        let ms = inputs::<Ctx>(r.calls.take(n - 1));
        if let Call::Process(x, o) = k {
            assert(inputs::<Ctx>(ks) =~= ms.push(x));
            lemma_given_one::<Ctx>(r.at[n - 1], x, o, r.at[n], ms);
        } else {
            assert(inputs::<Ctx>(ks) =~= ms);
            lemma_given_none::<Ctx>(r.at[n - 1], k, r.at[n], ms);
        }
    } else {
        let d = r.at[0];
        assert(nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper));
        assert(inputs::<Ctx>(ks).len() == 0);
        assert forall|q: Round| #[trigger] d.vote_keeper.kv(q) == votes_of::<Ctx>(d.me(), inputs::<Ctx>(ks), q) by { assert(d.vote_keeper.kv(q) =~= Seq::empty()); }
        assert forall|q: Round| #[trigger] d.proposal_keeper.props(q) == proposals_of::<Ctx>(d.me(), inputs::<Ctx>(ks), q) by { assert(d.proposal_keeper.props(q) =~= Seq::empty()); }
    }
}

proof fn lemma_prefix<Ctx: Context>(ks: Seq<Call<Ctx>>, n: int)
    requires 0 <= n <= ks.len(),
    ensures inputs::<Ctx>(ks.take(n)).is_prefix_of(inputs::<Ctx>(ks)),
    decreases ks.len() - n,
{
    if n == ks.len() { assert(ks.take(n) =~= ks); } else {
        lemma_prefix::<Ctx>(ks.drop_last(), n);
        assert(ks.take(n) =~= ks.drop_last().take(n));
        let prefix = inputs::<Ctx>(ks.take(n));
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] prefix[i] == inputs::<Ctx>(ks)[i] by {
            assert(prefix[i] == inputs::<Ctx>(ks.drop_last())[i]);
        }
    }
}

proof fn lemma_tables<Ctx: Context>(a: Driver<Ctx>, ms: Seq<Input<Ctx>>)
    requires a.wf(), holds_given::<Ctx>(a, ms),
    ensures books::<Ctx>(a) == tables::<Ctx>(a.me(), ms),
{
    let b = books::<Ctx>(a);
    let t = tables::<Ctx>(a.me(), ms);
    assert(b.votes =~= t.votes);
    assert(b.props =~= t.props);
    assert(b.commit =~= t.commit);
}

proof fn lemma_answer<Ctx: Context>(a: Driver<Ctx>, ms: Seq<Input<Ctx>>, v: SignedVote<Ctx>, h: History<Ctx>)
    requires a.wf(), holds_given::<Ctx>(a, ms), matches_history::<Ctx>(a, h), eligible::<Ctx>(a.me(), Input::Vote(v)),
    ensures forall|q: Round| #[trigger] answer::<Ctx>(a.vote_keeper, v, q, false) == unsaid::<Ctx>(a.me(), ms, h, v, q),
{
    hide(added);
    let c = a.me();
    let r = v.message.round;
    assert(a.vote_keeper.kv(r) == votes_of::<Ctx>(c, ms, r));
    assert forall|q: Round| #[trigger] answer::<Ctx>(a.vote_keeper, v, q, false) == unsaid::<Ctx>(c, ms, h, v, q) by {
        if let Some(o) = signal::<Ctx>(c, ms, v, q) { assert(a.vote_keeper.said(r, o) == (h.announced)(r, o)); }
    }
}

proof fn lemma_select<Ctx: Context>(a: Driver<Ctx>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, h: History<Ctx>)
    requires a.wf(), holds_given::<Ctx>(a, ms), matches_history::<Ctx>(a, h),
    ensures
        refusal::<Ctx>(a, m) == reject::<Ctx>(a.me(), ms, m),
        refusal::<Ctx>(a, m) is None ==> amounts_to::<Ctx>(a, m) == select_action::<Ctx>(a.me(), ms, h, m),
{
    hide(unsaid);
    reveal(amounts_to);
    lemma_tables::<Ctx>(a, ms);
    let c = a.me();
    let b = tables::<Ctx>(c, ms);
    assert(a.round_state.height == c.height);
    match m {
        Input::Vote(v) => if eligible::<Ctx>(c, m) {
            lemma_answer::<Ctx>(a, ms, v, h);
            assert(answer::<Ctx>(a.vote_keeper, v, h.at.round, false) == unsaid::<Ctx>(c, ms, h, v, h.at.round));
        },
        Input::SyncDecision(p) => { assert(a.vote_keeper.commit_certificates.spec_get(p.round) == commit_of::<Ctx>(c, ms, p.round)); },
        _ => {},
    }
}

proof fn lemma_reports<Ctx: Context>(a: Driver<Ctx>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, b: Driver<Ctx>, q: Round, o: VKOutput<ValueId<Ctx>>)
    requires a.wf(), holds_given::<Ctx>(a, ms), refusal::<Ctx>(a, m) is None, kept::<Ctx>(a, m, b),
    ensures b.vote_keeper.said(q, o) == (a.vote_keeper.said(q, o) || reports::<Ctx>(a.me(), ms, m, a.round_state.round, q, o)),
{
    hide(added);
    hide(pour_said);
    assert(a.vote_keeper.kv(q) == votes_of::<Ctx>(a.me(), ms, q));
    assert(a.vote_keeper.vals() == a.me().vals);
    match m {
        Input::Vote(v) => {
            assert(eligible::<Ctx>(a.me(), m));
            let r = choose|r: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(a.vote_keeper, b.vote_keeper, v, a.round_state.round, false, r);
        },
        Input::CommitCertificate(x) => { assert(poured_told::<Ctx>(a.vote_keeper, b.vote_keeper, x.round, x.spec_votes(), a.round_state.round)); },
        Input::PolkaCertificate(x) => { assert(poured_told::<Ctx>(a.vote_keeper, b.vote_keeper, x.round, x.spec_votes(), a.round_state.round)); },
        _ => {},
    }
}

proof fn lemma_history_one<Ctx: Context>(a: Driver<Ctx>, ms: Seq<Input<Ctx>>, m: Input<Ctx>, b: Driver<Ctx>, result: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    requires
        did::<Ctx>(a, Call::Process(m, result), b), holds_given::<Ctx>(a, ms),
        matches_history::<Ctx>(a, history::<Ctx>(a.me(), ms)),
    ensures matches_history::<Ctx>(b, history::<Ctx>(a.me(), ms.push(m))),
{
    hide(kept);
    hide(reports);
    hide(finish);
    hide(starting);
    hide(select_action);
    hide(reject);
    let h = history::<Ctx>(a.me(), ms);
    let next = history::<Ctx>(a.me(), ms.push(m));
    assert(ms.push(m).drop_last() =~= ms);
    assert(next == update_history::<Ctx>(a.me(), ms, h, m));
    lemma_select::<Ctx>(a, ms, m, h);
    if refusal::<Ctx>(a, m) is None {
        lemma_given_one::<Ctx>(a, m, result, b, ms);
        lemma_tables::<Ctx>(b, ms.push(m));
        assert(b.proposer == named::<Ctx>(h, m));
        assert(b.live() == available::<Ctx>(a.me(), b.proposer));
        assert(position::<Ctx>(told::<Ctx>(a, m)) == where_told::<Ctx>(h, m));
        assert(position::<Ctx>(b.round_state) == target::<Ctx>(a, m, b));
        assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] b.vote_keeper.said(q, o) == (next.announced)(q, o) by {
            lemma_reports::<Ctx>(a, ms, m, b, q, o);
        }
    }
}

proof fn lemma_history<Ctx: Context>(m: Machine<Ctx>, n: int)
    requires m.ok(), 0 <= n < m.run@.at.len(),
    ensures matches_history::<Ctx>(m.run@.at[n], history::<Ctx>(m.run@.at[0].me(), inputs::<Ctx>(m.run@.calls.take(n)))),
    decreases n,
{
    hide(processed);
    hide(update_history);
    hide(holds_given);
    hide(Driver::wf);
    let r = m.run@;
    let ks = r.calls.take(n);
    if n == 0 {
        assert(inputs::<Ctx>(ks).len() == 0);
        let d = r.at[0];
        assert(nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper));
    } else {
        lemma_history::<Ctx>(m, n - 1);
        lemma_holds_given::<Ctx>(m, n - 1);
        let a = r.at[n - 1];
        let b = r.at[n];
        let k = r.calls[n - 1];
        let ms = inputs::<Ctx>(r.calls.take(n - 1));
        assert(did::<Ctx>(a, r.calls[n - 1], r.at[n - 1 + 1]));
        assert(ks.drop_last() =~= r.calls.take(n - 1) && ks.last() == k);
        if let Call::Process(x, o) = k {
            assert(inputs::<Ctx>(ks) =~= ms.push(x));
            lemma_history_one::<Ctx>(a, ms, x, b, o);
        } else {
            assert(inputs::<Ctx>(ks) =~= ms);
            assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] b.vote_keeper.said(q, o) == a.vote_keeper.said(q, o) by {}
        }
    }
}

proof fn lemma_counted<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>, ms: Seq<Input<Ctx>>)
    requires did::<Ctx>(a, k, b), holds_given::<Ctx>(a, ms), matches_history::<Ctx>(a, history::<Ctx>(a.me(), ms)),
    ensures counted::<Ctx>(a.me(), ms, a, k),
{
    hide(select_action);
    hide(unsaid);
    hide(kept);
    let c = a.me();
    let h = history::<Ctx>(c, ms);
    if let Call::Process(m, result) = k {
        lemma_select::<Ctx>(a, ms, m, h);
        if let Input::Vote(v) = m {
            if eligible::<Ctx>(c, m) { lemma_answer::<Ctx>(a, ms, v, h); }
        }
        if refusal::<Ctx>(a, m) is None {
            assert(b.proposer == named::<Ctx>(h, m));
            assert(b.live() == available::<Ctx>(c, b.proposer));
            if result is Err {
                assert(b.round_state == told::<Ctx>(a, m));
                assert(b.round_state.round == where_told::<Ctx>(h, m).round);
            }
        }
    }
}

proof fn lemma_counted_prefix<Ctx: Context>(m: Machine<Ctx>, x: int)
    requires m.ok(), 0 <= x < m.run@.calls.len(),
    ensures counted_prefix::<Ctx>(m, x, m.run@.calls[x]),
{
    hide(did);
    hide(counted);
    let r = m.run@;
    let ms = inputs::<Ctx>(r.calls.take(x));
    lemma_prefix::<Ctx>(r.calls, x);
    assert(ms.is_prefix_of(m.given@@));
    assert(m.given@@.take(ms.len() as int) =~= ms);
    lemma_holds_given::<Ctx>(m, x);
    lemma_history::<Ctx>(m, x);
    assert(did::<Ctx>(r.at[x], r.calls[x], r.at[x + 1]));
    lemma_counted::<Ctx>(r.at[x], r.calls[x], r.at[x + 1], ms);
}

proof fn lemma_counted_from_inputs<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(),
    ensures counted_from_inputs::<Ctx>(m),
{
    hide(counted_prefix);
    let r = m.run@;
    assert forall|x: int| 0 <= x < r.calls.len() implies counted_prefix::<Ctx>(m, x, #[trigger] r.calls[x]) by {
        lemma_counted_prefix::<Ctx>(m, x);
    }
}

/// A certificate's votes only add to the evidence.
proof fn lemma_pairs_grow<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, ps: Seq<DoubleVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, a: Ctx::Address)
    ensures ps.is_prefix_of(pour_pairs::<Ctx>(vals, kv, ps, vs, a)),
    decreases vs.len(),
{
    if vs.len() > 0 { lemma_pairs_grow::<Ctx>(vals, kv, ps, vs.drop_last(), a); }
}

/// An input that is taken in.
proof fn lemma_remembers_input<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>, b: Driver<Ctx>)
    requires kept::<Ctx>(a, m, b),
    ensures remembers_all::<Ctx>(a, Call::Process(m, r), b),
{
    let (vk0, vk1) = (a.vote_keeper, b.vote_keeper);
    assert forall|x: Ctx::Address| (#[trigger] vk0.evidence.pairs(x)).is_prefix_of(vk1.evidence.pairs(x)) by {
        match m {
            Input::Vote(v) => { if x != v.message.validator_address { assert(vk1.evidence.pairs(x) == vk0.evidence.pairs(x)); } },
            Input::CommitCertificate(y) => { lemma_pairs_grow::<Ctx>(vk0.vals(), vk0.kv(y.round), vk0.evidence.pairs(x), y.spec_votes(), x); },
            Input::PolkaCertificate(y) => { lemma_pairs_grow::<Ctx>(vk0.vals(), vk0.kv(y.round), vk0.evidence.pairs(x), y.spec_votes(), x); },
            _ => {},
        }
    }
}

/// One call.
proof fn lemma_remembers<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>)
    requires did::<Ctx>(a, k, b),
    ensures remembers_all::<Ctx>(a, k, b),
{
    if let Call::Process(m, r) = k {
        if refusal::<Ctx>(a, m) is None { lemma_remembers_input::<Ctx>(a, m, r, b); } else { assert(b == a); }
    } else {
        let (vk0, vk1) = (a.vote_keeper, b.vote_keeper);
        assert forall|q: Round| #[trigger] vk0.polka(q) == vk1.polka(q) by {}
        assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk0.said(q, o) implies vk1.said(q, o) by {}
    }
}

/// So it is whatever calls were made of a machine.
pub proof fn lemma_forgets_nothing<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(),
    ensures forgets_nothing::<Ctx>(m),
{
    hide(did);
    hide(counted_from_inputs);
    hide(matches_history);
    hide(history);
    hide(holds_given);
    hide(remembers_all);
    let r = m.run@;
    lemma_counted_from_inputs::<Ctx>(m);
    lemma_holds_given::<Ctx>(m, r.calls.len() as int);
    lemma_history::<Ctx>(m, r.calls.len() as int);
    assert(r.calls.take(r.calls.len() as int) =~= r.calls);
    assert(r.at.last() == m.driver);
    assert forall|x: int| 0 <= x < r.calls.len() implies remembers_all::<Ctx>(r.at[x], #[trigger] r.calls[x], r.at[x + 1]) by {
        assert(did::<Ctx>(r.at[x], r.calls[x], r.at[x + 1]));
        lemma_remembers::<Ctx>(r.at[x], r.calls[x], r.at[x + 1]);
    }
}

} // verus!
