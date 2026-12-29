// Drive the Verus-compiled port and the pinned upstream driver side by side, on the same deterministic scenarios and random inputs.
//
// Compare results and public state. Proposal evidence has separate expectations for each side. `cluster` runs whole networks of
// validators, some faulty, whose hosts keep the host contract (docs/ghost-log/malachite/host-contract.md): there the theorem
// speaks, so agreement is checked too. `wild` gives one driver any input at all, whatever the contract says.
mod host;
use host::*;
use malachite_port::ports::malachite as port;
use malachitebft_core_driver as ud;
use malachitebft_core_state_machine::state as us;
use malachitebft_core_types::{self as ut, Context, SignedMessage, Timeout, TimeoutKind};
use malachitebft_core_votekeeper::keeper as uk;
use port::types as pt;
use std::collections::{BTreeMap, BTreeSet};
use std::panic::{catch_unwind, AssertUnwindSafe};
use vstd::prelude::Ghost;

// ---- the port's side of the same application ----

struct Pc;
struct PVal { id: u64, body: u64 }
struct PSet(Vec<pt::Validator<u64>>);
impl pt::Context for Pc { type Address = u64; type Height = u64; type Value = PVal; type Extension = u64; type Signature = u64; type ValidatorSet = PSet; }
impl pt::Leaf for PVal {
    fn clone(&self) -> Self { PVal { id: self.id, body: self.body } }
    fn eq(&self, o: &Self) -> bool { self.id == o.id && self.body == o.body }
}
impl pt::Value for PVal {
    type Id = u64;
    fn spec_id(&self) -> u64 { unreachable!() } // a specification function: never called
    fn id(&self) -> u64 { self.id }
}
impl pt::Leaf for PSet {
    fn clone(&self) -> Self { PSet(self.0.iter().map(|v| pt::Validator { address: v.address, voting_power: v.voting_power }).collect()) }
    fn eq(&self, o: &Self) -> bool { self.0.len() == o.0.len() && self.0.iter().zip(&o.0).all(|(a, b)| a.address == b.address && a.voting_power == b.voting_power) }
}
impl pt::ValidatorSet<u64> for PSet {
    fn vals(&self) -> vstd::seq::Seq<pt::Validator<u64>> { unreachable!() }
    fn law(&self) { unreachable!() }
    fn count(&self) -> usize { self.0.len() }
    fn total_voting_power(&self) -> u64 { self.0.iter().map(|v| v.voting_power).sum() }
    fn get_by_address(&self, a: &u64) -> Option<&pt::Validator<u64>> { self.0.iter().find(|v| v.address == *a) }
}

// ---- upstream's values as the port's ----

fn pround(r: Round) -> pt::Round { match r { Round::Nil => pt::Round::Nil, Round::Some(r) => pt::Round::Some(r) } }
fn pval(v: &Val) -> PVal { PVal { id: v.id, body: v.body } }
fn pext(e: &Option<ut::SignedExtension<Ctx>>) -> Option<pt::SignedExtension<Pc>> { e.as_ref().map(|e| pt::SignedMessage { message: e.message.0, signature: e.signature }) }
fn pvote(v: &ut::SignedVote<Ctx>) -> pt::SignedVote<Pc> {
    let m = &v.message;
    pt::SignedMessage {
        message: pt::Vote {
            typ: if m.typ == VoteType::Prevote { pt::VoteType::Prevote } else { pt::VoteType::Precommit },
            height: m.height.0, round: pround(m.round),
            value: match m.value { NilOrVal::Nil => pt::NilOrVal::Nil, NilOrVal::Val(x) => pt::NilOrVal::Val(x) },
            validator_address: m.from.0, extension: pext(&m.ext),
        },
        signature: v.signature,
    }
}
fn pprop(p: &Proposal) -> pt::Proposal<Pc> { pt::Proposal { height: p.height.0, round: pround(p.round), value: pval(&p.value), pol_round: pround(p.pol), validator_address: p.from.0 } }
fn psigned(p: &ut::SignedProposal<Ctx>) -> pt::SignedProposal<Pc> { pt::SignedMessage { message: pprop(&p.message), signature: p.signature } }
fn pkind(k: TimeoutKind) -> pt::TimeoutKind {
    match k {
        TimeoutKind::Propose => pt::TimeoutKind::Propose, TimeoutKind::Prevote => pt::TimeoutKind::Prevote, TimeoutKind::Precommit => pt::TimeoutKind::Precommit,
        TimeoutKind::Rebroadcast => pt::TimeoutKind::Rebroadcast, TimeoutKind::FinalizeHeight(d) => pt::TimeoutKind::FinalizeHeight(d.as_nanos()),
    }
}
fn pinput(i: &ud::Input<Ctx>) -> port::driver::input::Input<Pc> {
    use port::driver::input::Input as P;
    match i {
        ud::Input::NewRound(h, r, a) => P::NewRound(h.0, pround(*r), a.0),
        ud::Input::ProposeValue(r, v) => P::ProposeValue(pround(*r), pval(v)),
        ud::Input::Proposal(p, ok) => P::Proposal(psigned(p), if ok.is_valid() { pt::Validity::Valid } else { pt::Validity::Invalid }),
        ud::Input::Vote(v) => P::Vote(pvote(v)),
        ud::Input::CommitCertificate(c) => P::CommitCertificate(pt::ExtendedCommitCertificate {
            height: c.height.0, round: pround(c.round), value_id: c.value_id,
            commit_signatures: c.commit_signatures.iter().map(|s| pt::ExtendedCommitSignature { address: s.address.0, signature: s.signature, extension: pext(&s.extension) }).collect(),
        }),
        ud::Input::PolkaCertificate(c) => P::PolkaCertificate(pt::PolkaCertificate {
            height: c.height.0, round: pround(c.round), value_id: c.value_id,
            polka_signatures: c.polka_signatures.iter().map(|s| pt::PolkaSignature { address: s.address.0, signature: s.signature }).collect(),
        }),
        ud::Input::TimeoutElapsed(t) => P::TimeoutElapsed(pt::Timeout { kind: pkind(t.kind), round: pround(t.round) }),
        ud::Input::SyncDecision(p) => P::SyncDecision(pprop(p)),
    }
}

// ---- the port's values as upstream's ----

fn round(r: pt::Round) -> Round { match r { pt::Round::Nil => Round::Nil, pt::Round::Some(r) => Round::Some(r) } }
fn val(v: &PVal) -> Val { Val { id: v.id, body: v.body } }
fn typ(t: pt::VoteType) -> VoteType { match t { pt::VoteType::Prevote => VoteType::Prevote, pt::VoteType::Precommit => VoteType::Precommit } }
fn nov(v: &pt::NilOrVal<u64>) -> NilOrVal<u64> { match v { pt::NilOrVal::Nil => NilOrVal::Nil, pt::NilOrVal::Val(x) => NilOrVal::Val(*x) } }
fn ext(e: &Option<pt::SignedExtension<Pc>>) -> Option<ut::SignedExtension<Ctx>> { e.as_ref().map(|e| SignedMessage::new(Ext(e.message), e.signature)) }
fn vote(m: &pt::Vote<Pc>) -> Vote { Vote { typ: typ(m.typ), height: N(m.height), round: round(m.round), value: nov(&m.value), from: N(m.validator_address), ext: ext(&m.extension) } }
fn svote(v: &pt::SignedVote<Pc>) -> ut::SignedVote<Ctx> { SignedMessage::new(vote(&v.message), v.signature) }
fn svotes(v: &[pt::SignedVote<Pc>]) -> Vec<ut::SignedVote<Ctx>> { v.iter().map(svote).collect() }
// Compare stored and returned payloads independently of Vote::eq.
type FullVote = (ut::SignedVote<Ctx>, Option<ut::SignedExtension<Ctx>>);
fn full(v: ut::SignedVote<Ctx>) -> FullVote { let e = v.message.ext.clone(); (v, e) }
fn full_pair((a, b): (ut::SignedVote<Ctx>, ut::SignedVote<Ctx>)) -> (FullVote, FullVote) { (full(a), full(b)) }
fn full_votes(v: &[ut::SignedVote<Ctx>]) -> Vec<FullVote> { v.iter().cloned().map(full).collect() }
fn prop(p: &pt::Proposal<Pc>) -> Proposal { Proposal { height: N(p.height), round: round(p.round), value: val(&p.value), pol: round(p.pol_round), from: N(p.validator_address) } }
fn sprop(p: &pt::SignedProposal<Pc>) -> ut::SignedProposal<Ctx> { SignedMessage::new(prop(&p.message), p.signature) }
fn ok_of(v: pt::Validity) -> Validity { match v { pt::Validity::Valid => Validity::Valid, pt::Validity::Invalid => Validity::Invalid } }
fn timeout(t: &pt::Timeout) -> Timeout {
    let kind = match t.kind {
        pt::TimeoutKind::Propose => TimeoutKind::Propose, pt::TimeoutKind::Prevote => TimeoutKind::Prevote, pt::TimeoutKind::Precommit => TimeoutKind::Precommit,
        pt::TimeoutKind::Rebroadcast => TimeoutKind::Rebroadcast, pt::TimeoutKind::FinalizeHeight(n) => TimeoutKind::FinalizeHeight(std::time::Duration::from_nanos(n as u64)),
    };
    Timeout::new(round(t.round), kind)
}
fn output(o: &port::driver::output::Output<Pc>) -> ud::Output<Ctx> {
    use port::driver::output::Output as P;
    match o {
        P::NewRound(h, r) => ud::Output::NewRound(N(*h), round(*r)),
        P::Propose(p) => ud::Output::Propose(prop(p)),
        P::Vote(v) => ud::Output::Vote(vote(v)),
        P::Decide(r, p) => ud::Output::Decide(round(*r), prop(p)),
        P::ScheduleTimeout(t) => ud::Output::ScheduleTimeout(timeout(t)),
        P::GetValue(h, r, t) => ud::Output::GetValue(N(*h), round(*r), timeout(t)),
    }
}
fn error(e: &port::driver::error::Error<Pc>) -> ud::Error<Ctx> {
    use port::driver::error::Error as P;
    match e {
        P::NoProposer(h, r) => ud::Error::NoProposer(N(*h), round(*r)),
        P::ProposerNotFound(a) => ud::Error::ProposerNotFound(N(*a)),
        P::ValidatorNotFound(a) => ud::Error::ValidatorNotFound(N(*a)),
        P::InvalidProposalHeight { proposal_height, consensus_height } => ud::Error::InvalidProposalHeight { proposal_height: N(*proposal_height), consensus_height: N(*consensus_height) },
        P::InvalidVoteHeight { vote_height, consensus_height } => ud::Error::InvalidVoteHeight { vote_height: N(*vote_height), consensus_height: N(*consensus_height) },
        P::InvalidCertificateHeight { certificate_height, consensus_height } => ud::Error::InvalidCertificateHeight { certificate_height: N(*certificate_height), consensus_height: N(*consensus_height) },
        P::CertificateNotFound { round: r, value_id } => ud::Error::CertificateNotFound { round: round(*r), value_id: *value_id },
    }
}
fn rval(v: Option<&port::state_machine::state::RoundValue<PVal>>) -> Option<us::RoundValue<Val>> { v.map(|v| us::RoundValue::new(val(&v.value), round(v.round))) }
fn polka(c: &pt::PolkaCertificate<Pc>) -> ut::PolkaCertificate<Ctx> {
    ut::PolkaCertificate { height: N(c.height), round: round(c.round), value_id: c.value_id, polka_signatures: c.polka_signatures.iter().map(|s| ut::PolkaSignature { address: N(s.address), signature: s.signature }).collect() }
}
fn commit(c: &pt::ExtendedCommitCertificate<Pc>) -> ut::ExtendedCommitCertificate<Ctx> {
    ut::ExtendedCommitCertificate { height: N(c.height), round: round(c.round), value_id: c.value_id,
        commit_signatures: c.commit_signatures.iter().map(|s| ut::ExtendedCommitSignature { address: N(s.address), signature: s.signature, extension: ext(&s.extension) }).collect() }
}
fn entry(e: &pt::EnterRoundCertificate<Pc>) -> ut::EnterRoundCertificate<Ctx> {
    let c = &e.certificate;
    ut::EnterRoundCertificate {
        certificate: ut::RoundCertificate {
            height: N(c.height), round: round(c.round),
            cert_type: match c.cert_type { pt::RoundCertificateType::Skip => ut::RoundCertificateType::Skip, pt::RoundCertificateType::Precommit => ut::RoundCertificateType::Precommit },
            round_signatures: c.round_signatures.iter().map(|s| ut::RoundSignature { vote_type: typ(s.vote_type), value_id: nov(&s.value_id), address: N(s.address), signature: s.signature }).collect(),
        },
        enter_round: round(e.enter_round),
    }
}
fn said(o: &port::votekeeper::keeper::Output<u64>) -> uk::Output<u64> {
    use port::votekeeper::keeper::Output as P;
    match o {
        P::PolkaAny => uk::Output::PolkaAny, P::PolkaNil => uk::Output::PolkaNil, P::PolkaValue(v) => uk::Output::PolkaValue(*v),
        P::PrecommitAny => uk::Output::PrecommitAny, P::PrecommitValue(v) => uk::Output::PrecommitValue(*v), P::SkipRound(r) => uk::Output::SkipRound(round(*r)),
    }
}

// ---- random numbers ----

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    fn pick<'a, T>(&mut self, v: &'a [T]) -> &'a T { &v[self.below(v.len() as u64) as usize] }
}

// ---- two drivers in step ----

type Got = Result<Vec<ud::Output<Ctx>>, ud::Error<Ctx>>;
type Seen = BTreeMap<String, u64>;

type ProposalPair = (ut::SignedProposal<Ctx>, ut::SignedProposal<Ctx>);
type Pairs = BTreeMap<N, Vec<ProposalPair>>;

// Predict the two complete maps from inputs. Only automatic recording differs.
// Direct calls, even with two copies of one proposal, follow the same rule on both sides.
#[derive(Default)]
struct Expected {
    stored: BTreeMap<Round, Vec<(ut::SignedProposal<Ctx>, Validity)>>,
    upstream: Pairs,
    port: Pairs,
}

fn retain_pair(map: &mut Pairs, x: &ut::SignedProposal<Ctx>, y: &ut::SignedProposal<Ctx>) -> bool {
    let pairs = map.entry(y.message.from).or_default();
    if pairs.len() == 3 || pairs.iter().any(|(a, b)|
        (a.message == x.message && b.message == y.message) ||
        (b.message == x.message && a.message == y.message)) { return false; }
    pairs.push((x.clone(), y.clone()));
    true
}

impl Expected {
    fn hear(&mut self, p: &ut::SignedProposal<Ctx>, verdict: Validity) {
        let row = self.stored.entry(p.message.round).or_default();
        if let Some((_, previous)) = row.iter_mut().find(|(q, _)| q.message == p.message) {
            if *previous == verdict { return; }
            *previous = Validity::Valid;
        } else {
            row.push((p.clone(), verdict));
        }
        if row.len() > 1 {
            let first = &row[0].0;
            retain_pair(&mut self.upstream, first, p);
            if first.message != p.message { retain_pair(&mut self.port, first, p); }
        }
    }
}

struct Pair { height: N, expected: Expected, up: ud::Driver<Ctx>, po: port::machine::Machine<Pc>, rounds: BTreeSet<Round>, ids: BTreeSet<u64>, addrs: Vec<N> }

impl Pair {
    fn new(h: N, set: &Set, me: N) -> Self {
        let up = ud::Driver::new(Ctx, h, set.clone(), me, ud::ThresholdParams::default());
        let ps = PSet(set.0.iter().map(|v| pt::Validator { address: v.address.0, voting_power: v.power }).collect());
        let po = port::machine::Machine::<Pc>::new(Pc, h.0, ps, me.0, pt::ThresholdParams::default(), Ghost::assume_new());
        let mut addrs: Vec<N> = set.0.iter().map(|v| v.address).collect();
        addrs.push(N(999));
        Pair { height: h, expected: Expected::default(), up, po, rounds: BTreeSet::from([Round::Nil, Round::new(0)]), ids: BTreeSet::new(), addrs }
    }
    fn next_height(&mut self, h: N, set: &Set, seen: &mut Seen) {
        *seen.entry("move_to_height calls".into()).or_default() += 1;
        self.height = h;
        self.expected = Expected::default();
        self.up.move_to_height(h, set.clone());
        let ps = PSet(set.0.iter().map(|v| pt::Validator { address: v.address.0, voting_power: v.power }).collect());
        self.po.move_to_height(h.0, ps, Ghost::assume_new());
        self.addrs.extend(set.0.iter().map(|v| v.address));
        self.addrs.sort(); self.addrs.dedup();
        self.same();
    }
    fn note(&mut self, i: &ud::Input<Ctx>) {
        let mut at = |r: Round| { self.rounds.insert(r); };
        match i {
            ud::Input::NewRound(_, r, _) => at(*r),
            ud::Input::ProposeValue(r, v) => { at(*r); self.ids.insert(v.id); }
            ud::Input::Proposal(p, _) => { at(p.message.round); at(p.message.pol); self.ids.insert(p.message.value.id); }
            ud::Input::Vote(v) => { at(v.message.round); if let NilOrVal::Val(x) = v.message.value { self.ids.insert(x); } }
            ud::Input::CommitCertificate(c) => { at(c.round); self.ids.insert(c.value_id); }
            ud::Input::PolkaCertificate(c) => { at(c.round); self.ids.insert(c.value_id); }
            ud::Input::TimeoutElapsed(t) => at(t.round),
            ud::Input::SyncDecision(p) => { at(p.round); self.ids.insert(p.value.id); }
        }
    }
    fn process(&mut self, i: ud::Input<Ctx>, seen: &mut Seen) -> Option<Got> {
        self.note(&i);
        // A wild NewRound can change height while retaining the proposal keeper.
        if let ud::Input::NewRound(h, _, _) = &i { self.height = *h; }
        if let ud::Input::Proposal(p, ok) = &i {
            if p.message.height == self.height { self.expected.hear(p, *ok); }
        }
        let j = pinput(&i);
        let said = format!("{i:?}");
        // outside the contract one of upstream's own assertions may fail; the port proves that inside it none does
        let a = match catch_unwind(AssertUnwindSafe(|| self.up.process(i))) { Ok(a) => a, Err(_) => return None };
        let b = match self.po.process(j) { Ok(v) => Ok(v.iter().map(output).collect::<Vec<_>>()), Err(e) => Err(error(&e)) };
        assert_eq!(a, b, "on {said}");
        if let (Ok(xs), Ok(ys)) = (&a, &b) {
            for (x, y) in xs.iter().zip(ys) {
                if let (ud::Output::Vote(v), ud::Output::Vote(w)) = (x, y) { assert_eq!(v.ext, w.ext); }
            }
        }
        let (eligible, different) = self.same();
        if eligible { *seen.entry("upstream predicate after process (F2)".into()).or_default() += 1; }
        if different { *seen.entry("unequal proposal evidence maps after process".into()).or_default() += 1; }
        let word = |s: String| s.split(|c: char| !c.is_alphanumeric()).next().unwrap().to_string();
        *seen.entry(format!("input {}", word(said))).or_default() += 1;
        match &a {
            Ok(v) => for o in v { *seen.entry(format!("output {}", word(format!("{o:?}")))).or_default() += 1; },
            Err(e) => *seen.entry(format!("error {}", word(format!("{e:?}")))).or_default() += 1,
        }
        Some(a)
    }
    /// The four calls about evidence.
    fn compare_vote(&mut self, v: &ut::SignedVote<Ctx>, seen: &mut Seen) {
        let a = self.up.votes_mut().detect_equivocation(v.clone());
        let b = self.po.detect_vote_equivocation(pvote(v)).map(|(x, y)| (svote(&x), svote(&y)));
        assert_eq!(a.clone().map(full_pair), b.map(full_pair));
        if a.is_some() { *seen.entry("double votes found".into()).or_default() += 1; }
        self.same();
    }
    fn record(&mut self, x: &ut::SignedProposal<Ctx>, y: &ut::SignedProposal<Ctx>, seen: &mut Seen) {

        let a = self.up.record_proposal_evidence(x.clone(), y.clone());
        let b = self.po.record_proposal_evidence(psigned(x), psigned(y));
        assert_eq!(a, retain_pair(&mut self.expected.upstream, x, y));
        assert_eq!(b, retain_pair(&mut self.expected.port, x, y));
        *seen.entry("explicit proposal recording calls".into()).or_default() += 1;
        if a != b { *seen.entry("unequal explicit proposal recording results".into()).or_default() += 1; }
        if a { *seen.entry("double proposals recorded".into()).or_default() += 1; }
        self.same();
    }
    fn take(&mut self, seen: &mut Seen) {
        *seen.entry("vote and proposal evidence takes".into()).or_default() += 1;
        let (a, b) = (self.up.take_vote_evidence(), self.po.take_vote_evidence());
        let (c, d) = (self.up.take_proposal_evidence(), self.po.take_proposal_evidence());
        self.same_evidence(&a, &b, &c, &d);
        self.expected.upstream.clear();
        self.expected.port.clear();
        self.same();
    }
    /// Count the old upstream predicate and actual map inequality independently.
    /// The predicate holds while a pair of equal proposals is kept, from F2 or recorded by the host, so it does not count occurrences of F2.
    fn same_evidence(&self, a: &malachitebft_core_votekeeper::EvidenceMap<Ctx>, b: &port::votekeeper::evidence::EvidenceMap<Pc>, c: &ud::EvidenceMap<Ctx>, d: &port::driver::proposal_keeper::EvidenceMap<Pc>) -> (bool, bool) {
        assert_eq!((a.is_empty(), a.len()), (b.is_empty(), b.len()));
        assert_eq!((c.is_empty(), c.len()), (self.expected.upstream.is_empty(), self.expected.upstream.len()));
        assert_eq!((d.is_empty(), d.len()), (self.expected.port.is_empty(), self.expected.port.len()));
        let mut eligible = false;
        let mut different = c.len() != d.len();
        for w in &self.addrs {
            assert_eq!(a.get(w).map(|v| v.iter().cloned().map(full_pair).collect::<Vec<_>>()),
                b.get(&w.0).map(|v| v.iter().map(|(x, y)| full_pair((svote(x), svote(y)))).collect::<Vec<_>>()));
            let raw = c.get(w);
            let port = d.get(&w.0).map(|v| v.iter().map(|(x, y)| (sprop(x), sprop(y))).collect::<Vec<_>>());
            eligible |= raw.is_some_and(|v| v.iter().any(|(x, y)| x.message == y.message));
            different |= raw != port.as_ref();
            assert_eq!(raw, self.expected.upstream.get(w));
            assert_eq!(port.as_ref(), self.expected.port.get(w));
        }
        assert_eq!(different, self.expected.upstream != self.expected.port);
        (eligible, different)
    }
    fn same(&self) -> (bool, bool) {
        let (u, p) = (&self.up, &self.po.driver);
        let (a, b) = (u.round_state(), p.round_state());
        let step = |s| match s {
            port::state_machine::state::Step::Unstarted => us::Step::Unstarted,
            port::state_machine::state::Step::Propose => us::Step::Propose,
            port::state_machine::state::Step::Prevote => us::Step::Prevote,
            port::state_machine::state::Step::Precommit => us::Step::Precommit,
            port::state_machine::state::Step::Commit => us::Step::Commit,
        };
        assert_eq!((a.height, a.round, a.step), (N(b.height), round(b.round), step(b.step)));
        assert_eq!((&a.locked, &a.valid, &a.decision), (&rval(b.locked.as_ref()), &rval(b.valid.as_ref()), &rval(b.decision.as_ref())));
        assert_eq!(format!("{:?}", a.scheduled_timeouts), format!("ScheduledTimeouts {{ bits: {} }}", b.scheduled_timeouts.bits));
        assert_eq!((u.height(), u.round(), u.step()), (N(p.height()), round(p.round()), step(p.step())));
        assert_eq!((u.step_is_propose(), u.step_is_prevote(), u.step_is_precommit(), u.step_is_commit()), (p.step_is_propose(), p.step_is_prevote(), p.step_is_precommit(), p.step_is_commit()));
        assert_eq!(u.valid_value().cloned(), rval(p.valid_value()));
        assert_eq!(u.decided_value(), p.decided_value().map(|(r, v)| (round(r), val(&v))));
        assert_eq!((*u.address(), u.proposer_address().copied()), (N(*p.address()), p.proposer_address().map(|a| N(*a))));
        assert_eq!(u.get_proposer().map(|v| (v.address, v.power)), p.get_proposer().map(|v| (N(v.address), v.voting_power)).map_err(|e| error(&e)));
        assert_eq!((u.last_prevote().cloned(), u.last_precommit().cloned()), (p.last_prevote().map(vote), p.last_precommit().map(vote)));
        assert_eq!(u.last_prevote().and_then(|v| v.ext.clone()), p.last_prevote().and_then(|v| ext(&v.extension)));
        assert_eq!(u.last_precommit().and_then(|v| v.ext.clone()), p.last_precommit().and_then(|v| ext(&v.extension)));
        assert_eq!(u.round_certificate().cloned(), p.round_certificate().map(entry));
        assert_eq!((u.pending_inputs().len(), p.pending_inputs().len()), (0, 0));
        assert_eq!(u.validator_set().0.iter().map(|v| (v.address, v.power)).collect::<Vec<_>>(), p.validator_set().0.iter().map(|v| (N(v.address), v.voting_power)).collect::<Vec<_>>());
        let (uv, pv) = (u.votes(), p.votes());
        assert_eq!(uv.total_weight(), pv.total_weight());
        let comparison = self.same_evidence(uv.evidence(), pv.evidence(), u.proposals().evidence(), p.proposals().evidence());
        for r in &self.rounds {
            let q = pround(*r);
            match (uv.per_round(*r), pv.per_round(q)) {
                (None, None) => {}
                (Some(x), Some(y)) => {
                    assert_eq!(full_votes(x.received_votes()), full_votes(&svotes(y.received_votes())));
                    assert_eq!(x.emitted_outputs().iter().cloned().collect::<BTreeSet<_>>(), y.emitted_outputs.items.iter().map(said).collect());
                    assert_eq!(x.emitted_outputs().len(), y.emitted_outputs.items.len());
                    assert_eq!(x.polka_certificate().cloned(), y.polka_certificate().map(polka));
                    assert_eq!(x.addresses_weights().sum(), y.addresses_weights.sum());
                    for w in &self.addrs { assert_eq!(x.addresses_weights().get(w), y.addresses_weights.get(&w.0)); }
                    for (t, s) in [(VoteType::Prevote, pt::VoteType::Prevote), (VoteType::Precommit, pt::VoteType::Precommit)] {
                        assert_eq!(x.votes().weight_sum(t), y.votes.weight_sum(s, Ghost::assume_new(), Ghost::assume_new()));
                        assert_eq!(x.votes().get_weight(t, &NilOrVal::Nil), y.votes.get_weight(s, &pt::NilOrVal::Nil, Ghost::assume_new(), Ghost::assume_new()));
                        for id in &self.ids { assert_eq!(x.votes().get_weight(t, &NilOrVal::Val(*id)), y.votes.get_weight(s, &pt::NilOrVal::Val(*id), Ghost::assume_new(), Ghost::assume_new())); }
                    }
                }
                _ => panic!("one keeper has round {r}, the other has not"),
            }
            assert_eq!(uv.commit_certificate_for_round(*r).cloned(), pv.commit_certificate_for_round(q).map(commit));
            let list = |v: &[(pt::SignedProposal<Pc>, pt::Validity)]| v.iter().map(|(p, k)| (sprop(p), ok_of(*k))).collect::<Vec<_>>();
            assert_eq!(u.proposals_and_validities_for_round(*r).to_vec(), list(&p.proposals_and_validities_for_round(q)));
            for (t, s) in [(VoteType::Prevote, pt::VoteType::Prevote), (VoteType::Precommit, pt::VoteType::Precommit)] {
                assert_eq!(uv.is_threshold_met(r, t, ut::Threshold::Nil), pv.is_threshold_met(&q, s, pt::Threshold::Nil));
                assert_eq!(uv.is_threshold_met(r, t, ut::Threshold::Any), pv.is_threshold_met(&q, s, pt::Threshold::Any));
            }
            for id in &self.ids {
                assert_eq!(u.commit_certificate(*r, id).cloned(), p.commit_certificate(q, id).map(commit));
                assert_eq!(u.polka_certificate(*r, id).cloned(), p.polka_certificate(q, id).map(polka));
                assert_eq!(full_votes(&u.restore_precommits(*r, id)), full_votes(&svotes(&p.restore_precommits(q, id))));
                assert_eq!(u.proposal_and_validity_for_round_and_value(*r, *id).cloned(), p.proposal_and_validity_for_round_and_value(q, *id).map(|(x, k)| (sprop(x), ok_of(*k))));
                assert_eq!(u.valid_proposal_for_round_and_value(*r, *id).cloned(), p.valid_proposal_for_round_and_value(q, *id).map(sprop));
                for (t, s) in [(VoteType::Prevote, pt::VoteType::Prevote), (VoteType::Precommit, pt::VoteType::Precommit)] {
                    assert_eq!(uv.is_threshold_met(r, t, ut::Threshold::Value(*id)), pv.is_threshold_met(&q, s, pt::Threshold::Value(*id)));
                }
            }
        }
        comparison
    }
    /// What the keeper says of a vote before it is given.
    fn ask_about(&self, v: &ut::SignedVote<Ctx>) {
        let (a, b, w) = (self.up.votes(), self.po.driver.votes(), pvote(v));
        assert_eq!((a.has_vote(v), a.is_saturated_conflict(v), a.conflicting_vote(v).cloned().map(full), a.has_equivocation_evidence(v), a.can_record_equivocation(v)),
            (b.has_vote(&w), b.is_saturated_conflict(&w), b.conflicting_vote(&w).map(svote).map(full), b.has_equivocation_evidence(&w), b.can_record_equivocation(&w)));
    }
}

// ---- validators and their messages ----

fn powers(r: &mut Rng) -> Vec<u64> {
    let n = 1 + r.below(7) as usize;
    match r.below(6) {
        0 | 1 => vec![1; n],
        2 => (0..n).map(|_| 1 + r.below(10)).collect(),
        3 => (0..n).map(|i| if i == 0 { 1 + r.below(3) } else { r.below(4) }).collect(), // some have none
        4 => vec![u64::MAX / n as u64; n],                                                 // the total is close to the largest
        _ => (0..n).map(|i| 1 << i).collect(),
    }
}
fn set(p: &[u64]) -> Set { Set(p.iter().enumerate().map(|(i, p)| Validator { address: N(10 + i as u64), power: *p }).collect()) }
fn sign<M>(m: M, r: &mut Rng) -> SignedMessage<Ctx, M> { SignedMessage::new(m, r.below(1 << 20)) }
fn quorum(set: &Set, who: impl Iterator<Item = N>) -> bool {
    let who: BTreeSet<N> = who.collect();
    let w: u128 = set.0.iter().filter(|v| who.contains(&v.address)).map(|v| v.power as u128).sum();
    3 * w > 2 * set.0.iter().map(|v| v.power as u128).sum::<u128>()
}
fn a_value(r: &mut Rng) -> Val { let id = r.below(4); Val { id, body: id * 100 + 7 } }

struct World { h: N, set: Set, votes: Vec<ut::SignedVote<Ctx>>, props: Vec<ut::SignedProposal<Ctx>> }
impl World {
    fn proposer(&self, r: Round) -> N { self.set.0[(self.h.0 + r.as_u32().unwrap() as u64) as usize % self.set.0.len()].address }
    /// The votes ever cast for (kind, round, id) as a certificate, if they are a quorum.
    fn cast(&self, t: VoteType, rd: Round, id: u64, r: &mut Rng) -> Option<Vec<&ut::SignedVote<Ctx>>> {
        let mut v: Vec<_> = self.votes.iter().filter(|v| v.message.typ == t && v.message.height == self.h && v.message.round == rd && v.message.value == NilOrVal::Val(id)).collect();
        if r.one_in(2) { v.reverse(); }
        if !r.one_in(4) { let mut had = BTreeSet::new(); v.retain(|x| had.insert(x.message.from)); }
        quorum(&self.set, v.iter().map(|v| v.message.from)).then_some(v)
    }
    fn certificate(&self, r: &mut Rng) -> Option<ud::Input<Ctx>> {
        let v = &r.pick(if self.votes.is_empty() { return None } else { &self.votes }).message;
        let NilOrVal::Val(id) = v.value else { return None };
        if v.height != self.h { return None; }
        let got = self.cast(v.typ, v.round, id, r)?;
        Some(if v.typ == VoteType::Precommit { ud::Input::CommitCertificate(commits(self.h, v.round, id, &got)) } else { ud::Input::PolkaCertificate(polkas(self.h, v.round, id, &got)) })
    }
}
fn commits(height: N, round: Round, value_id: u64, v: &[&ut::SignedVote<Ctx>]) -> ut::ExtendedCommitCertificate<Ctx> {
    ut::ExtendedCommitCertificate { height, round, value_id, commit_signatures: v.iter().map(|v| ut::ExtendedCommitSignature { address: v.message.from, signature: v.signature, extension: v.message.ext.clone() }).collect() }
}
fn polkas(height: N, round: Round, value_id: u64, v: &[&ut::SignedVote<Ctx>]) -> ut::PolkaCertificate<Ctx> {
    ut::PolkaCertificate { height, round, value_id, polka_signatures: v.iter().map(|v| ut::PolkaSignature { address: v.message.from, signature: v.signature }).collect() }
}

// ---- a network of validators whose hosts keep the contract ----

struct Node { me: N, d: Pair, start: Option<Round>, asked: Option<Round>, timers: Vec<Timeout>, due: Vec<ud::Input<Ctx>>, inbox: Vec<ud::Input<Ctx>> }

fn cluster(r: &mut Rng, seen: &mut Seen) {
    let p = powers(r);
    let set = set(&p);
    let total: u128 = p.iter().map(|x| *x as u128).sum();
    // the faulty have less than a third
    let (mut bad, mut w) = (vec![], 0u128);
    for v in &set.0 { if r.one_in(3) && 3 * (w + v.power as u128) < total { w += v.power as u128; bad.push(v.address); } }
    let h = N(1 + r.below(5));
    let mut world = World { h, set: set.clone(), votes: vec![], props: vec![] };
    let mut nodes: Vec<Node> = set.0.iter().filter(|v| !bad.contains(&v.address))
        .map(|v| Node { me: v.address, d: Pair::new(h, &set, v.address), start: Some(Round::new(0)), asked: None, timers: vec![], due: vec![], inbox: vec![] }).collect();
    let slow = 2 + r.below(12);
    let loss = [0, 0, 5, 3][r.below(4) as usize];
    for _ in 0..40 + r.below(260) {
        // the faulty say anything in their own names, and propose when it is their turn
        if !bad.is_empty() && r.one_in(4) {
            let from = *r.pick(&bad);
            let rd = Round::new(r.below(4) as u32);
            if r.one_in(3) {
                let rd = (0..8).map(Round::new).find(|q| world.proposer(*q) == from).unwrap_or(rd);
                if world.proposer(rd) == from {
                    let pol = if r.one_in(2) { Round::Nil } else { Round::new(r.below(4) as u32) };
                    let m = sign(Proposal { height: h, round: rd, value: a_value(r), pol, from }, r);
                    world.props.push(m.clone());
                    for n in nodes.iter_mut() { if r.one_in(2) { let ok = verdict(&m.message, r); n.inbox.push(ud::Input::Proposal(m.clone(), ok)); } }
                }
            } else {
                let typ = if r.one_in(2) { VoteType::Prevote } else { VoteType::Precommit };
                let value = if r.one_in(3) { NilOrVal::Nil } else { NilOrVal::Val(a_value(r).id) };
                let ext = r.one_in(4).then(|| sign(Ext(r.below(9)), r));
                let m = sign(Vote { typ, height: h, round: rd, value, from, ext }, r);
                world.votes.push(m.clone());
                for n in nodes.iter_mut() { if r.one_in(2) { n.inbox.push(ud::Input::Vote(m.clone())); } }
            }
        }
        let k = r.below(nodes.len() as u64) as usize;
        let mut sent: Vec<ud::Input<Ctx>> = vec![];
        {
            let n = &mut nodes[k];
            let i = if !n.due.is_empty() && !r.one_in(20) { n.due.remove(0) }
                else if n.start.is_some() && !r.one_in(4) {
                    let q = n.start.take().unwrap();
                    // the round may have gone on since the driver asked
                    if n.d.up.step() != us::Step::Unstarted || (n.d.up.round() != q && n.d.up.round() != Round::Nil) { continue; }
                    ud::Input::NewRound(h, q, world.proposer(q))
                }
                else if n.asked.is_some() && r.one_in(2) {
                    let q = n.asked.take().unwrap();
                    ud::Input::ProposeValue(q, a_value(r))
                }
                else if !n.timers.is_empty() && r.one_in(slow) { let j = r.below(n.timers.len() as u64) as usize; ud::Input::TimeoutElapsed(n.timers.remove(j)) }
                else if r.one_in(40) { let k = *r.pick(&[TimeoutKind::Propose, TimeoutKind::Prevote, TimeoutKind::Precommit, TimeoutKind::Rebroadcast, TimeoutKind::FinalizeHeight(std::time::Duration::from_millis(3))]); ud::Input::TimeoutElapsed(Timeout::new(Round::new(r.below(3) as u32), k)) }
                else if r.one_in(12) {
                    match world.certificate(r) {
                        Some(ud::Input::CommitCertificate(c)) if n.d.up.proposer_address().is_some() && r.one_in(2) => {
                            // a decision from a peer: the certificate, then the value
                            let q = world.props.iter().find(|p| p.message.value.id == c.value_id).map(|p| Proposal { height: h, round: c.round, value: p.message.value.clone(), pol: Round::Nil, from: world.proposer(c.round) });
                            if let Some(q) = q { n.due.push(ud::Input::SyncDecision(q)); }
                            ud::Input::CommitCertificate(c)
                        }
                        Some(c) => c,
                        None => continue,
                    }
                }
                else if r.one_in(40) && !world.props.is_empty() { ud::Input::SyncDecision(r.pick(&world.props).message.clone()) }
                else if r.one_in(40) && !world.votes.is_empty() {
                    // refused: another height, or nobody's
                    let mut v = r.pick(&world.votes).clone();
                    if r.one_in(2) { v.message.height = N(h.0 + 1); } else { v.message.from = N(999); }
                    ud::Input::Vote(v)
                }
                else if r.one_in(60) && !world.props.is_empty() { let mut p = r.pick(&world.props).clone(); p.message.height = N(0); ud::Input::Proposal(p, Validity::Valid) }
                else if !n.inbox.is_empty() {
                    let j = r.below(n.inbox.len() as u64) as usize;
                    if r.one_in(10) { n.inbox[j].clone() } else { n.inbox.swap_remove(j) } // some arrive twice
                }
                else { continue };
            // These standalone evidence APIs impose no equivocation precondition.
            // Exercise arbitrary pairs and heights. Do not interpret the counts as accusations.
            if let ud::Input::Vote(v) = &i { n.d.ask_about(v); if r.one_in(20) { n.d.compare_vote(v, seen); } }
            if r.one_in(200) && world.props.len() > 1 { let (x, y) = (r.pick(&world.props).clone(), r.pick(&world.props).clone()); if x.message.from == y.message.from { n.d.record(&x, &y, seen); } }
            if r.one_in(300) { n.d.take(seen); }
            for o in n.d.process(i, seen).expect("an assertion of upstream fails").unwrap_or_default() {
                match o {
                    ud::Output::NewRound(_, q) => n.start = Some(q),
                    ud::Output::GetValue(_, q, t) => { n.asked = Some(q); n.timers.push(t); }
                    ud::Output::ScheduleTimeout(t) => n.timers.push(t),
                    ud::Output::Propose(p) => { let m = sign(p, r); world.props.push(m.clone()); n.due.push(ud::Input::Proposal(m.clone(), Validity::Valid)); sent.push(ud::Input::Proposal(m, Validity::Valid)); }
                    ud::Output::Vote(v) => {
                        assert_eq!(v.from, n.me);
                        let e = (v.typ == VoteType::Precommit && r.one_in(2)).then(|| sign(Ext(r.below(9)), r));
                        let m = sign(Vote { ext: e, ..v }, r);
                        world.votes.push(m.clone());
                        n.due.push(ud::Input::Vote(m.clone()));
                        sent.push(ud::Input::Vote(m));
                    }
                    ud::Output::Decide(..) => {}
                }
            }
            // a value that was asked for in a round that is over is not wanted any more
            if let Some(q) = n.asked { if n.d.up.round() != q || n.d.up.step() != us::Step::Propose { n.asked = None; } }
        }
        for m in sent {
            for (j, n) in nodes.iter_mut().enumerate() {
                if j != k && !(loss > 0 && r.one_in(loss)) {
                    n.inbox.push(match &m { ud::Input::Proposal(p, _) => ud::Input::Proposal(p.clone(), verdict(&p.message, r)), m => m.clone() });
                }
            }
        }
    }
    let done: Vec<_> = nodes.iter().filter_map(|n| n.d.up.decided_value()).collect();
    assert!(done.iter().all(|d| d.1.id == done[0].1.id), "two decisions: {done:?}");
    *seen.entry("clusters".into()).or_default() += 1;
    if done.len() > 1 { *seen.entry("clusters with two or more decisions".into()).or_default() += 1; }
    if done.iter().any(|d| d.0 != Round::new(0)) { *seen.entry("clusters that decide a later round".into()).or_default() += 1; }
    if r.one_in(4) {
        let q = set_changed(&set, r);
        for n in nodes.iter_mut() { n.d.next_height(N(h.0 + 1), &q, seen); let a = q.0[0].address; n.d.process(ud::Input::NewRound(N(h.0 + 1), Round::new(0), a), seen).expect("an assertion of upstream fails").unwrap(); }
    }
}
fn set_changed(s: &Set, r: &mut Rng) -> Set { let mut s = s.clone(); if s.0.len() > 1 && r.one_in(2) { s.0.pop(); } s.0[0].power = 1 + r.below(5); if s.0.iter().map(|v| v.power as u128).sum::<u128>() > u64::MAX as u128 { s.0.truncate(1); } s }
/// The application's verdict: the same everywhere, but that now and then a value is not yet known to be valid.
fn verdict(p: &Proposal, r: &mut Rng) -> Validity { if p.value.id == 3 || r.one_in(30) { Validity::Invalid } else { Validity::Valid } }

// ---- one driver, any input ----

fn wild(r: &mut Rng, seen: &mut Seen) {
    let p = powers(r);
    let set = set(&p);
    let h = N(3);
    let me = r.pick(&set.0).address;
    let mut d = Pair::new(h, &set, me);
    let rd = |r: &mut Rng| if r.one_in(12) { Round::Nil } else { Round::new(r.below(3) as u32) };
    let hh = |r: &mut Rng| if r.one_in(12) { N(r.below(5)) } else { h };
    let addr = |r: &mut Rng| if r.one_in(12) { N(999) } else { r.pick(&set.0).address };
    let v = |r: &mut Rng| Val { id: r.below(3), body: r.below(2) };
    let mut counts = Seen::new();
    let mut last: Option<ud::Input<Ctx>> = None;
    for _ in 0..5 + r.below(60) {
        let one_vote = |r: &mut Rng| {
            let value = if r.one_in(4) { NilOrVal::Nil } else { NilOrVal::Val(r.below(3)) };
            let ext = r.one_in(4).then(|| sign(Ext(r.below(3)), r));
            let typ = if r.one_in(2) { VoteType::Prevote } else { VoteType::Precommit };
            let m = Vote { typ, height: hh(r), round: rd(r), value, from: addr(r), ext };
            SignedMessage::new(m, r.below(2))
        };
        let i = match r.below(16) {
            0 | 1 => ud::Input::NewRound(hh(r), rd(r), addr(r)),
            2 => ud::Input::ProposeValue(rd(r), v(r)),
            3 | 4 | 5 => {
                let round = rd(r);
                // upstream keeps one proposer to a round: the host sees to it
                let from = N(10 + (round.as_i64() + 1) as u64 % set.0.len() as u64);
                let m = Proposal { height: hh(r), round, value: v(r), pol: rd(r), from };
                ud::Input::Proposal(SignedMessage::new(m, r.below(2)), if r.one_in(3) { Validity::Invalid } else { Validity::Valid })
            }
            6 | 7 | 8 | 9 | 10 => ud::Input::Vote(one_vote(r)),
            11 => ud::Input::CommitCertificate(ut::ExtendedCommitCertificate { height: hh(r), round: rd(r), value_id: r.below(3), commit_signatures: (0..r.below(8)).map(|_| ut::ExtendedCommitSignature { address: addr(r), signature: r.below(2), extension: r.one_in(3).then(|| sign(Ext(1), r)) }).collect() }),
            12 => ud::Input::PolkaCertificate(ut::PolkaCertificate { height: hh(r), round: rd(r), value_id: r.below(3), polka_signatures: (0..r.below(8)).map(|_| ut::PolkaSignature { address: addr(r), signature: r.below(2) }).collect() }),
            13 | 14 => ud::Input::TimeoutElapsed(Timeout::new(rd(r), *r.pick(&[TimeoutKind::Propose, TimeoutKind::Prevote, TimeoutKind::Precommit, TimeoutKind::Rebroadcast, TimeoutKind::FinalizeHeight(std::time::Duration::from_secs(1))]))),
            _ => ud::Input::SyncDecision(Proposal { height: hh(r), round: rd(r), value: v(r), pol: rd(r), from: addr(r) }),
        };
        let i = match &last { Some(j) if r.one_in(10) => j.clone(), _ => i };
        last = Some(i.clone());
        if r.one_in(6) { let w = one_vote(r); d.ask_about(&w); d.compare_vote(&w, seen); }
        if r.one_in(30) { d.take(seen); }
        if d.process(i, &mut counts).is_none() { *seen.entry("wild runs that end in a failed assertion of upstream's".into()).or_default() += 1; return; }
        for (key, n) in &mut counts {
            if *n > 0 && (key.starts_with("unequal ") || key.starts_with("upstream predicate")) {
                *seen.entry(format!("wild {key}")).or_default() += *n;
                *n = 0;
            }
        }
        *seen.entry("wild calls".into()).or_default() += 1;
    }
}

// ---- thresholds ----

fn thresholds(r: &mut Rng) {
    let wide = |r: &mut Rng| match r.below(4) { 0 => r.below(10), 1 => u64::MAX - r.below(10), 2 => r.next() >> r.below(64), _ => r.next() };
    let (n, d) = if r.one_in(2) { *r.pick(&[(2, 3), (1, 3)]) } else { (wide(r), wide(r)) };
    let (a, b) = (ut::ThresholdParam::new(n, d), pt::ThresholdParam::new(n, d));
    let total = wide(r);
    let near = (total as u128 * n as u128 / (d as u128).max(1)) as u64;
    for w in [wide(r), near, near.wrapping_add(1), near.wrapping_sub(1)] {
        assert_eq!((a.is_met(w, total), a.is_met(w, total)), (b.is_met(w, total), w as u128 * d as u128 > total as u128 * n as u128));
    }
    if d > 0 { assert_eq!(a.min_expected(total), b.min_expected(total)); }
}

// Exercise the same calls as the standalone regression test, including the
// out-of-contract starts. A panic on either side fails this entire comparison.
mod scenarios;
mod trial {
    use super::{host::{say::*, *}, pt, ud, Got, Pair, Seen};

    pub type Subject = Pair;
    pub fn new(me: N) -> Subject {
        let d = Pair::new(H, &four(), me);
        d.same();
        d
    }
    pub fn view(d: &Subject) -> &ud::Driver<Ctx> { &d.up }
    pub fn process(d: &mut Subject, i: ud::Input<Ctx>) -> Got {
        d.process(i, &mut Seen::new()).expect("upstream panicked in a paired recovery scenario")
    }
    pub fn threshold(n: u64, total: u64, least: u64) -> (u64, bool, bool) {
        let p = pt::ThresholdParam::new(n, 3);
        (p.min_expected(total), p.is_met(least - 1, total), p.is_met(least, total))
    }
}

/// Exercise membership, both insertion paths, the outer signature and the
/// extension upgrade independently of the pseudo-random network stream.
fn evidence_equality() {
    use host::say::{H, four};
    let mut d = Pair::new(H, &four(), N(2));
    let mut seen = Seen::new();
    let first = host::say::vote(1, VoteType::Precommit, 0, Some(7));
    let second = host::say::vote(1, VoteType::Precommit, 0, Some(8));
    let mut changed = second.clone();
    changed.message.ext = Some(SignedMessage::new(Ext(55), 56));
    assert_eq!(second, changed);
    assert_ne!(full(second.clone()), full(changed.clone()));
    d.process(ud::Input::NewRound(H, Round::new(0), N(1)), &mut seen).unwrap().unwrap();
    for v in [&first, &second] { d.process(ud::Input::Vote(v.clone()), &mut seen).unwrap().unwrap(); }
    d.ask_about(&changed);
    assert!(d.up.votes().has_equivocation_evidence(&changed));
    assert!(!d.up.votes().can_record_equivocation(&changed));
    d.compare_vote(&changed, &mut seen);
    assert!(!seen.contains_key("double votes found"));
    d.process(ud::Input::Vote(changed.clone()), &mut seen).unwrap().unwrap();
    assert_eq!(d.up.votes().evidence().get(&N(1)).unwrap().len(), 1);
    assert!(d.up.votes().evidence().get(&N(1)).unwrap()[0].1.message.ext.is_none());
    d.take(&mut seen);
    let mut extended = first.clone();
    extended.message.ext = changed.message.ext.clone();
    d.process(ud::Input::Vote(extended.clone()), &mut seen).unwrap().unwrap();
    d.compare_vote(&changed, &mut seen);
    let mut signed_again = changed.clone();
    signed_again.signature += 1;
    d.ask_about(&signed_again);
    assert!(d.up.votes().can_record_equivocation(&signed_again));
    d.compare_vote(&signed_again, &mut seen);
    let pairs = d.up.votes().evidence().get(&N(1)).unwrap();
    assert_eq!(pairs.len(), 2);
    assert_eq!(full_pair(pairs[0].clone()), (full(extended), full(changed)));
    assert_eq!(seen["double votes found"], 2);
    d.take(&mut seen);
    println!("Signed-vote evidence equality, full payload retention and two takes passed");
}

fn main() {
    evidence_equality();
    println!("Paired recovery checks on pin and port");
    scenarios::run();
    let n: u64 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(40_000);
    let mut r = Rng(0x7e4d_e241);
    let mut seen = Seen::new();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |i| if !i.location().is_some_and(|l| l.file().contains("core-")) { hook(i) }));
    for _ in 0..n {
        cluster(&mut r, &mut seen);
        for _ in 0..4 { wild(&mut r, &mut seen); }
    }
    for _ in 0..n * 20 { thresholds(&mut r); }
    for (k, v) in &seen { println!("{v:>10}  {k}"); }
    for k in ["input NewRound", "input ProposeValue", "input Proposal", "input Vote", "input CommitCertificate", "input PolkaCertificate", "input TimeoutElapsed", "input SyncDecision",
        "output NewRound", "output Propose", "output Vote", "output Decide", "output ScheduleTimeout", "output GetValue",
        "error NoProposer", "error ValidatorNotFound", "error InvalidProposalHeight", "error InvalidVoteHeight", "error CertificateNotFound",
        "move_to_height calls", "vote and proposal evidence takes", "double votes found", "double proposals recorded", "clusters with two or more decisions", "clusters that decide a later round", "wild calls"] {
        assert!(seen.get(k).copied().unwrap_or(0) > 0, "no {k}");
    }
    let _ = Ctx.select_proposer(&set(&[1]), N(1), Round::new(0));
    println!("{n} networks, {} wild trials, {} threshold trials", n * 4, n * 20);
    println!("All comparisons passed, including separate proposal evidence expectations for the pin and port.");
}
