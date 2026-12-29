//! What a driver keeps and shows, it was given: every stored vote, proposal and certificate, every signature in a certificate that it
//! made itself, and every message kept as evidence is one that a call of this height brought, signature included.
use vstd::prelude::*;
use super::types::*;
use super::view::*;
use super::votekeeper::tally::*;
use super::votekeeper::evidence::{equivocates, with_pair};
use super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied, threshold_of, two_thirds};
use super::driver::input::Input;
use super::driver::output::*;
use super::driver::error::Error;
use super::driver::proposal_keeper::*;
use super::driver::coupling::*;
use super::driver::claims::*;
use super::driver::feed::lemma_pour;
use super::driver::glue::lemma_filtered;
use super::driver::driver::{Driver, begun, lemma_filter_one_each};
use super::machine::*;
use crate::protocol::Tendermint::node::Me;
use crate::protocol::Tendermint::types::{power, quorum, lemma_power_mono};

verus! {

// ---------------------------------------------------------------
// What was given
// ---------------------------------------------------------------

/// Signed messages and certificates that calls brought.
#[verifier::reject_recursive_types(Ctx)]
pub struct Given<Ctx: Context> {
    /// Votes, by themselves or in a certificate, with inputs that were not refused.
    pub votes: ISet<SignedVote<Ctx>>,
    /// Commit certificates that were not refused.
    pub commits: ISet<ExtendedCommitCertificate<Ctx>>,
    /// Proposals that were not refused.
    pub proposals: ISet<SignedProposal<Ctx>>,
    /// Votes that the host had compared with the stored ones.
    pub compared: ISet<SignedVote<Ctx>>,
    /// Proposals that the host had recorded as evidence.
    pub recorded: ISet<SignedProposal<Ctx>>,
}

/// What one call brings a driver.
pub open spec fn brings<Ctx: Context>(c: Me<Sh<Ctx>>, k: Call<Ctx>) -> Given<Ctx> {
    let none = Given::<Ctx> { votes: ISet::empty(), commits: ISet::empty(), proposals: ISet::empty(), compared: ISet::empty(), recorded: ISet::empty() };
    match k {
        Call::Process(m, _) => if !eligible::<Ctx>(c, m) { none } else {
            match m {
                Input::Vote(v) => Given { votes: ISet::empty().insert(v), ..none },
                Input::CommitCertificate(x) => Given { votes: ISet::new(|v: SignedVote<Ctx>| x.spec_votes().contains(v)), commits: ISet::empty().insert(x), ..none },
                Input::PolkaCertificate(x) => Given { votes: ISet::new(|v: SignedVote<Ctx>| x.spec_votes().contains(v)), ..none },
                Input::Proposal(p, _) => Given { proposals: ISet::empty().insert(p), ..none },
                _ => none,
            }
        },
        Call::CompareVote(v, _) => Given { compared: ISet::empty().insert(v), ..none },
        Call::RecordProposals(x, y, _) => Given { recorded: ISet::empty().insert(x).insert(y), ..none },
        _ => none,
    }
}

/// What call `i` of the run brought.
pub open spec fn brought_at<Ctx: Context>(r: Run<Ctx>, i: int) -> Given<Ctx> { brings::<Ctx>(r.at[0].me(), r.calls[i]) }

/// What the first `n` calls of the run brought.
pub open spec fn given_by<Ctx: Context>(r: Run<Ctx>, n: int) -> Given<Ctx> {
    Given {
        votes: ISet::new(|v: SignedVote<Ctx>| exists|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).votes.contains(v)),
        commits: ISet::new(|x: ExtendedCommitCertificate<Ctx>| exists|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).commits.contains(x)),
        proposals: ISet::new(|p: SignedProposal<Ctx>| exists|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).proposals.contains(p)),
        compared: ISet::new(|v: SignedVote<Ctx>| exists|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).compared.contains(v)),
        recorded: ISet::new(|p: SignedProposal<Ctx>| exists|i: int| 0 <= i < n && (#[trigger] brought_at::<Ctx>(r, i)).recorded.contains(p)),
    }
}

// ---------------------------------------------------------------
// What is shown
// ---------------------------------------------------------------

/// Every stored vote was given.
pub open spec fn votes_given<Ctx: Context>(vk: VoteKeeper<Ctx>, g: Given<Ctx>) -> bool {
    forall|r: Round, i: int| 0 <= i < vk.kv(r).len() ==> g.votes.contains(#[trigger] vk.kv(r)[i])
}

/// Every stored commit certificate was given, for its round.
pub open spec fn commits_given<Ctx: Context>(vk: VoteKeeper<Ctx>, g: Given<Ctx>) -> bool {
    forall|r: Round| (#[trigger] vk.commit_certificates.spec_get(r)) matches Some(x) ==> x.round == r && g.commits.contains(x)
}

/// Every stored proposal was given.
pub open spec fn proposals_given<Ctx: Context>(pk: ProposalKeeper<Ctx>, g: Given<Ctx>) -> bool {
    forall|r: Round, i: int| 0 <= i < pk.props(r).len() ==> g.proposals.contains((#[trigger] pk.props(r)[i]).0)
}

/// Some vote given has this kind, height, round, value, sender and signature.
pub open spec fn signed_vote<Ctx: Context>(g: Given<Ctx>, k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, sig: Ctx::Signature) -> bool {
    exists|v: SignedVote<Ctx>| #[trigger] g.votes.contains(v) && v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id
        && v.message.validator_address == a && v.signature == sig
}

/// A polka certificate that can be shown for round `r`: two thirds of the voting power, no one twice, and each signature is that of
/// a prevote for the certificate's value that was given.
pub open spec fn polka_given<Ctx: Context>(c: PolkaCertificate<Ctx>, h: Ctx::Height, r: Round, vals: Seq<(Ctx::Address, nat)>, g: Given<Ctx>) -> bool {
    let ss = c.polka_signatures@;
    &&& c.height == h && c.round == r && quorum(vals, polka_signers::<Ctx>(c))
    &&& forall|i: int, j: int| 0 <= i < j < ss.len() ==> (#[trigger] ss[i]).address != (#[trigger] ss[j]).address
    &&& forall|i: int| 0 <= i < ss.len() ==> signed_vote::<Ctx>(g, VoteType::Prevote, h, r, NilOrVal::Val(c.value_id), (#[trigger] ss[i]).address, ss[i].signature)
}

/// Each signature of a round certificate is that of a vote for its round that was given.
pub open spec fn round_given<Ctx: Context>(e: EnterRoundCertificate<Ctx>, h: Ctx::Height, g: Given<Ctx>) -> bool {
    let ss = e.certificate.round_signatures@;
    &&& e.certificate.height == h
    &&& forall|i: int| 0 <= i < ss.len() ==> signed_vote::<Ctx>(g, (#[trigger] ss[i]).vote_type, h, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature)
}

/// Whatever is kept as evidence was given, or handed over by the host for that purpose, and shows an equivocation: two votes of the
/// validator, of one kind and round, for different values, or its two different proposals for one height and round. For a pair of
/// proposals that the host had recorded, the host answers.
pub open spec fn evidence_given<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, g: Given<Ctx>) -> bool {
    &&& forall|a: Ctx::Address, i: int| 0 <= i < vk.evidence.pairs(a).len() ==> {
        let x = #[trigger] vk.evidence.pairs(a)[i];
        (g.votes.contains(x.0) || g.compared.contains(x.0)) && (g.votes.contains(x.1) || g.compared.contains(x.1)) && equivocates::<Ctx>(x, a)
    }
    &&& forall|a: Ctx::Address, i: int| 0 <= i < pk.evidence.pairs(a).len() ==> {
        let x = #[trigger] pk.evidence.pairs(a)[i];
        (g.recorded.contains(x.0) && g.recorded.contains(x.1)) || (g.proposals.contains(x.0) && g.proposals.contains(x.1) && proposed_twice::<Ctx>(x, a))
    }
}

/// All that the driver keeps and shows was given.
pub open spec fn shows_given<Ctx: Context>(d: Driver<Ctx>, g: Given<Ctx>) -> bool {
    let (vk, pk, h) = (d.vote_keeper, d.proposal_keeper, d.round_state.height);
    &&& votes_given::<Ctx>(vk, g) && commits_given::<Ctx>(vk, g) && proposals_given::<Ctx>(pk, g) && evidence_given::<Ctx>(vk, pk, g)
    &&& forall|r: Round| (#[trigger] vk.polka(r)) matches Some(c) ==> polka_given::<Ctx>(c, h, r, vk.vals(), g)
    &&& d.round_certificate matches Some(e) ==> round_given::<Ctx>(e, h, g)
}

/// The machine shows nothing that its calls did not bring.
pub open spec fn shows_only_given<Ctx: Context>(m: Machine<Ctx>) -> bool { shows_given::<Ctx>(m.driver, given_by::<Ctx>(m.run@, m.run@.calls.len() as int)) }

// ---------------------------------------------------------------
// The proof, call by call
// ---------------------------------------------------------------

/// `g` has all of `x`.
pub open spec fn covers<Ctx: Context>(g: Given<Ctx>, x: Given<Ctx>) -> bool {
    &&& x.votes.subset_of(g.votes) && x.commits.subset_of(g.commits) && x.proposals.subset_of(g.proposals)
    &&& x.compared.subset_of(g.compared) && x.recorded.subset_of(g.recorded)
}

/// With a commit certificate come its votes.
pub open spec fn whole<Ctx: Context>(g: Given<Ctx>) -> bool {
    forall|x: ExtendedCommitCertificate<Ctx>, i: int| #[trigger] g.commits.contains(x) && 0 <= i < x.spec_votes().len() ==> g.votes.contains(#[trigger] x.spec_votes()[i])
}

proof fn lemma_more_given<Ctx: Context>(d: Driver<Ctx>, g0: Given<Ctx>, g: Given<Ctx>)
    requires shows_given::<Ctx>(d, g0), covers::<Ctx>(g, g0),
    ensures shows_given::<Ctx>(d, g),
{
    let h = d.round_state.height;
    lemma_signed_more::<Ctx>(g0, g);
    assert forall|r: Round| (#[trigger] d.vote_keeper.polka(r)) is Some implies polka_given::<Ctx>(d.vote_keeper.polka(r)->Some_0, h, r, d.vote_keeper.vals(), g) by {
        assert(polka_given::<Ctx>(d.vote_keeper.polka(r)->Some_0, h, r, d.vote_keeper.vals(), g0));
    }
}

proof fn lemma_signed_more<Ctx: Context>(g0: Given<Ctx>, g: Given<Ctx>)
    requires covers::<Ctx>(g, g0),
    ensures forall|k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, sig: Ctx::Signature| #[trigger] signed_vote::<Ctx>(g0, k, h, r, id, a, sig) ==> signed_vote::<Ctx>(g, k, h, r, id, a, sig),
{
    assert forall|k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, sig: Ctx::Signature| #[trigger] signed_vote::<Ctx>(g0, k, h, r, id, a, sig) implies signed_vote::<Ctx>(g, k, h, r, id, a, sig) by {
        let v = choose|v: SignedVote<Ctx>| #[trigger] g0.votes.contains(v) && v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id
            && v.message.validator_address == a && v.signature == sig;
        assert(g.votes.contains(v));
    }
}

/// A polka certificate made of given votes that are two thirds.
proof fn lemma_polka_given<Ctx: Context>(c: PolkaCertificate<Ctx>, k: Seq<SignedVote<Ctx>>, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, vals: Seq<(Ctx::Address, nat)>, g: Given<Ctx>)
    requires
        polka_made::<Ctx>(c, k, h, r, id), one_each::<Ctx>(k), two_thirds(vals, tally::<Ctx>(vals, k, VoteType::Prevote, id)),
        forall|i: int| 0 <= i < k.len() ==> g.votes.contains(#[trigger] k[i]) && k[i].message.height == h && k[i].message.round == r,
    ensures polka_given::<Ctx>(c, h, r, vals, g),
{
    let p = says::<Ctx>(VoteType::Prevote, h, r, id);
    let f = k.filter(p);
    let ss = c.polka_signatures@;
    lemma_filtered::<Ctx>(k, p);
    lemma_filter_one_each::<Ctx>(k, p);
    assert forall|i: int| 0 <= i < ss.len() implies signed_vote::<Ctx>(g, VoteType::Prevote, h, r, NilOrVal::Val(c.value_id), (#[trigger] ss[i]).address, ss[i].signature) by {
        assert(ss[i] == polka_sig::<Ctx>(f[i]));
        assert(k.contains(f[i]) && p(f[i]));
        let j = choose|j: int| 0 <= j < k.len() && k[j] == f[i];
        assert(g.votes.contains(k[j]));
    }
    assert forall|i: int, j: int| 0 <= i < j < ss.len() implies (#[trigger] ss[i]).address != (#[trigger] ss[j]).address by {
        assert(ss[i] == polka_sig::<Ctx>(f[i]) && ss[j] == polka_sig::<Ctx>(f[j]));
        assert(p(f[i]) && p(f[j]));
    }
    assert forall|i: int| 0 <= i < vals.len() && casts::<Ctx>(k, VoteType::Prevote, id)((#[trigger] vals[i]).0) implies polka_signers::<Ctx>(c)(vals[i].0) by {
        let a = vals[i].0;
        let j = choose|j: int| 0 <= j < k.len() && #[trigger] is_vote::<Ctx>(k[j], VoteType::Prevote, a) && k[j].message.value == id;
        assert(k.contains(k[j]) && p(k[j]));
        let m = choose|m: int| 0 <= m < f.len() && f[m] == k[j];
        assert(ss[m] == polka_sig::<Ctx>(f[m]));
        assert(ss[m].address == a);
    }
    lemma_power_mono(vals, casts::<Ctx>(k, VoteType::Prevote, id), polka_signers::<Ctx>(c));
}

/// The votes stored when a certificate completes a polka.
proof fn lemma_completed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>)
    requires one_each::<Ctx>(kv),
    ensures completes::<Ctx>(vals, kv, vs) matches Some((v, k)) ==> {
        &&& vs.contains(v) && one_each::<Ctx>(k) && two_thirds(vals, tally::<Ctx>(vals, k, VoteType::Prevote, v.message.value))
        &&& forall|i: int| 0 <= i < k.len() ==> vs.contains(#[trigger] k[i]) || kv.contains(k[i])
    },
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        lemma_completed::<Ctx>(vals, kv, d);
        lemma_pour::<Ctx>(vals, kv, vs);
        assert(vs.contains(vs.last())) by { assert(vs[vs.len() - 1] == vs.last()); }
        if completes::<Ctx>(vals, kv, d) is Some {
            assert forall|x: SignedVote<Ctx>| #[trigger] d.contains(x) implies vs.contains(x) by {
                let i = choose|i: int| 0 <= i < d.len() && d[i] == x;
                assert(vs[i] == x);
            }
        }
    }
}

/// The evidence that a certificate's votes leave is of those votes and the stored ones.
proof fn lemma_pairs_given<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, ps: Seq<DoubleVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, a: Ctx::Address, g: Given<Ctx>)
    requires
        one_each::<Ctx>(kv), forall|i: int| 0 <= i < kv.len() ==> g.votes.contains(#[trigger] kv[i]), forall|i: int| 0 <= i < vs.len() ==> g.votes.contains(#[trigger] vs[i]),
        forall|i: int| 0 <= i < ps.len() ==> (g.votes.contains((#[trigger] ps[i]).0) || g.compared.contains(ps[i].0)) && (g.votes.contains(ps[i].1) || g.compared.contains(ps[i].1)),
    ensures
        forall|i: int| 0 <= i < pour::<Ctx>(vals, kv, vs).len() ==> g.votes.contains(#[trigger] pour::<Ctx>(vals, kv, vs)[i]),
        ({
            let qs = pour_pairs::<Ctx>(vals, kv, ps, vs, a);
            forall|i: int| 0 <= i < qs.len() ==> (g.votes.contains((#[trigger] qs[i]).0) || g.compared.contains(qs[i].0)) && (g.votes.contains(qs[i].1) || g.compared.contains(qs[i].1))
        }),
    decreases vs.len(),
{
    let k1 = pour::<Ctx>(vals, kv, vs);
    lemma_pour::<Ctx>(vals, kv, vs);
    assert forall|i: int| 0 <= i < k1.len() implies g.votes.contains(#[trigger] k1[i]) by {
        if vs.contains(k1[i]) { let j = choose|j: int| 0 <= j < vs.len() && vs[j] == k1[i]; assert(g.votes.contains(vs[j])); }
        else { let j = choose|j: int| 0 <= j < kv.len() && kv[j] == k1[i]; assert(g.votes.contains(kv[j])); }
    }
    if vs.len() > 0 {
        let d = vs.drop_last();
        let v = vs.last();
        assert(vs[vs.len() - 1] == v);
        assert forall|i: int| 0 <= i < d.len() implies g.votes.contains(#[trigger] d[i]) by { assert(d[i] == vs[i]); }
        lemma_pairs_given::<Ctx>(vals, kv, ps, d, a, g);
        lemma_pour::<Ctx>(vals, kv, d);
        let k = pour::<Ctx>(vals, kv, d);
        let p = pour_pairs::<Ctx>(vals, kv, ps, d, a);
        let qs = pour_pairs::<Ctx>(vals, kv, ps, vs, a);
        let j = idx::<Ctx>(k, v.message.typ, a);
        lemma_idx::<Ctx>(k, v.message.typ, a);
        if v.message.validator_address == a && conflicts::<Ctx>(k, v) { assert(g.votes.contains(k[j])); }
        assert forall|i: int| 0 <= i < qs.len() implies (g.votes.contains((#[trigger] qs[i]).0) || g.compared.contains(qs[i].0)) && (g.votes.contains(qs[i].1) || g.compared.contains(qs[i].1)) by {
            if i < p.len() { assert(qs[i] == p[i]); } else { assert(qs[i] == (k[j], v)); }
        }
    }
}

/// The votes a driver stores are of its height and their round.
proof fn lemma_stored_votes<Ctx: Context>(d: Driver<Ctx>, r: Round)
    requires d.wf(),
    ensures
        one_each::<Ctx>(d.vote_keeper.kv(r)), forall|i: int| 0 <= i < d.vote_keeper.kv(r).len() ==> (#[trigger] d.vote_keeper.kv(r)[i]).message.round == r && d.vote_keeper.kv(r)[i].message.height == d.round_state.height,
{
    d.vote_keeper.lemma_kv(r);
    assert(votes_in::<Ctx>(d.me(), d.vote_keeper, d.st()));
}

/// All of the pairs' votes were given, or compared.
pub open spec fn pairs_given<Ctx: Context>(ps: Seq<DoubleVote<Ctx>>, g: Given<Ctx>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> (g.votes.contains((#[trigger] ps[i]).0) || g.compared.contains(ps[i].0)) && (g.votes.contains(ps[i].1) || g.compared.contains(ps[i].1))
}

/// What a round's votes become: `kv` before, `kv1` after, of height `h`.
pub open spec fn round_ok<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, h: Ctx::Height, q: Round, g: Given<Ctx>) -> bool {
    &&& one_each::<Ctx>(kv)
    &&& forall|i: int| 0 <= i < kv.len() ==> g.votes.contains(#[trigger] kv[i]) && kv[i].message.height == h && kv[i].message.round == q
}

/// One vote.
proof fn lemma_vote_given<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round, o: Option<VKOutput<ValueId<Ctx>>>, h: Ctx::Height, g: Given<Ctx>)
    requires
        vote_applied::<Ctx>(vk0, vk1, v, now, false, o), round_ok::<Ctx>(vk0.vals(), vk0.kv(v.message.round), h, v.message.round, g), g.votes.contains(v), v.message.height == h,
        forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk0.evidence.pairs(a), g),
    ensures
        round_ok::<Ctx>(vk0.vals(), vk1.kv(v.message.round), h, v.message.round, g), forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk1.evidence.pairs(a), g),
        vk1.polka(v.message.round) != vk0.polka(v.message.round) ==> (vk1.polka(v.message.round) matches Some(c) && polka_given::<Ctx>(c, h, v.message.round, vk0.vals(), g)),
{
    let q = v.message.round;
    let (kv, kv1) = (vk0.kv(q), vk1.kv(q));
    lemma_added::<Ctx>(kv, v, false);
    lemma_idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
    assert forall|i: int| 0 <= i < kv1.len() implies g.votes.contains(#[trigger] kv1[i]) && kv1[i].message.height == h && kv1[i].message.round == q by {
        if kv1[i] != v {
            assert(kv.contains(kv1[i]));
            let j = choose|j: int| 0 <= j < kv.len() && kv[j] == kv1[i];
            assert(g.votes.contains(kv[j]));
        }
    }
    assert forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk1.evidence.pairs(a), g) by {
        let (ps, qs) = (vk0.evidence.pairs(a), vk1.evidence.pairs(a));
        assert(pairs_given::<Ctx>(ps, g));
        assert forall|i: int| 0 <= i < qs.len() implies (g.votes.contains((#[trigger] qs[i]).0) || g.compared.contains(qs[i].0)) && (g.votes.contains(qs[i].1) || g.compared.contains(qs[i].1)) by {
            if i < ps.len() { assert(qs[i] == ps[i]); } else { assert(g.votes.contains(kv[idx::<Ctx>(kv, v.message.typ, a)])); }
        }
    }
    if vk1.polka(q) != vk0.polka(q) { lemma_polka_given::<Ctx>(vk1.polka(q)->Some_0, kv1, h, q, v.message.value, vk0.vals(), g); }
}

/// A certificate's votes.
proof fn lemma_pour_given<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, q: Round, vs: Seq<SignedVote<Ctx>>, h: Ctx::Height, g: Given<Ctx>)
    requires
        poured::<Ctx>(vk0, vk1, q, vs), round_ok::<Ctx>(vk0.vals(), vk0.kv(q), h, q, g), one_each::<Ctx>(vk1.kv(q)),
        forall|i: int| 0 <= i < vs.len() ==> g.votes.contains(#[trigger] vs[i]) && vs[i].message.height == h && vs[i].message.round == q,
        forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk0.evidence.pairs(a), g),
    ensures
        forall|i: int| 0 <= i < vk1.kv(q).len() ==> g.votes.contains(#[trigger] vk1.kv(q)[i]), forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk1.evidence.pairs(a), g),
        vk1.polka(q) != vk0.polka(q) ==> (vk1.polka(q) matches Some(c) && polka_given::<Ctx>(c, h, q, vk0.vals(), g)),
{
    let vals = vk0.vals();
    let kv = vk0.kv(q);
    assert forall|a: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk1.evidence.pairs(a), g) by {
        assert(pairs_given::<Ctx>(vk0.evidence.pairs(a), g));
        lemma_pairs_given::<Ctx>(vals, kv, vk0.evidence.pairs(a), vs, a, g);
    }
    lemma_pairs_given::<Ctx>(vals, kv, Seq::empty(), vs, arbitrary(), g);
    lemma_completed::<Ctx>(vals, kv, vs);
    if vk1.polka(q) != vk0.polka(q) {
        let (v, k) = completes::<Ctx>(vals, kv, vs)->Some_0;
        let m = choose|m: int| 0 <= m < vs.len() && vs[m] == v;
        assert(vs[m].message.height == h);
        assert forall|i: int| 0 <= i < k.len() implies g.votes.contains(#[trigger] k[i]) && k[i].message.height == h && k[i].message.round == q by {
            if vs.contains(k[i]) { let j = choose|j: int| 0 <= j < vs.len() && vs[j] == k[i]; assert(g.votes.contains(vs[j])); }
            else { let j = choose|j: int| 0 <= j < kv.len() && kv[j] == k[i]; assert(g.votes.contains(kv[j])); }
        }
        lemma_polka_given::<Ctx>(vk1.polka(q)->Some_0, k, h, q, v.message.value, vals, g);
    }
}

/// The vote keeper after a vote or a certificate.
proof fn lemma_votes_step<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, b: Driver<Ctx>, g: Given<Ctx>)
    requires
        a.wf(), b.wf(), b.round_state.height == a.round_state.height, refusal::<Ctx>(a, m) is None, kept::<Ctx>(a, m, b), m is Vote || m is CommitCertificate || m is PolkaCertificate,
        shows_given::<Ctx>(a, g), covers::<Ctx>(g, brings::<Ctx>(a.me(), Call::Process(m, Ok(arbitrary())))),
    ensures
        votes_given::<Ctx>(b.vote_keeper, g), commits_given::<Ctx>(b.vote_keeper, g),
        forall|r: Round| (#[trigger] b.vote_keeper.polka(r)) matches Some(c) ==> polka_given::<Ctx>(c, b.round_state.height, r, b.vote_keeper.vals(), g),
        forall|x: Ctx::Address| pairs_given::<Ctx>(#[trigger] b.vote_keeper.evidence.pairs(x), g),
{
    hide(poured);
    let (vk0, vk1, h, vals) = (a.vote_keeper, b.vote_keeper, a.round_state.height, a.vote_keeper.vals());
    let new = brings::<Ctx>(a.me(), Call::Process(m, Ok(arbitrary())));
    let (q, vs) = match m {
        Input::Vote(v) => (v.message.round, seq![v]),
        Input::CommitCertificate(x) => (x.round, x.spec_votes()),
        Input::PolkaCertificate(x) => (x.round, x.spec_votes()),
        _ => (Round::Nil, Seq::empty()),
    };
    lemma_stored_votes::<Ctx>(a, q);
    lemma_stored_votes::<Ctx>(b, q);
    assert(round_ok::<Ctx>(vals, vk0.kv(q), h, q, g));
    assert forall|i: int| 0 <= i < vs.len() implies g.votes.contains(#[trigger] vs[i]) && vs[i].message.height == h && vs[i].message.round == q by {
        assert(vs.contains(vs[i]));
        assert(new.votes.contains(vs[i]));
    }
    assert forall|x: Ctx::Address| pairs_given::<Ctx>(#[trigger] vk0.evidence.pairs(x), g) by {
        assert forall|i: int| 0 <= i < vk0.evidence.pairs(x).len() implies ({
            let y = #[trigger] vk0.evidence.pairs(x)[i];
            (g.votes.contains(y.0) || g.compared.contains(y.0)) && (g.votes.contains(y.1) || g.compared.contains(y.1))
        }) by {}
    }
    if let Input::Vote(v) = m {
        let o = choose|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, a.round_state.round, false, o);
        assert(vs[0] == v);
        lemma_vote_given::<Ctx>(vk0, vk1, v, a.round_state.round, o, h, g);
    } else {
        lemma_pour_given::<Ctx>(vk0, vk1, q, vs, h, g);
        assert(vk1.vals() == vals && (forall|r: Round| r != q ==> #[trigger] vk1.kv(r) == vk0.kv(r)) && (forall|r: Round| r != q ==> #[trigger] vk1.polka(r) == vk0.polka(r))) by { reveal(poured); }
    }
    assert forall|r: Round, i: int| 0 <= i < vk1.kv(r).len() implies g.votes.contains(#[trigger] vk1.kv(r)[i]) by {
        if r != q { assert(vk1.kv(r) == vk0.kv(r)); assert(g.votes.contains(vk0.kv(r)[i])); }
    }
    assert forall|r: Round| (#[trigger] vk1.polka(r)) is Some implies polka_given::<Ctx>(vk1.polka(r)->Some_0, h, r, vals, g) by {
        if r != q || vk1.polka(r) == vk0.polka(r) { assert(vk1.polka(r) == vk0.polka(r)); }
    }
    assert forall|r: Round| (#[trigger] vk1.commit_certificates.spec_get(r)) is Some implies vk1.commit_certificates.spec_get(r)->Some_0.round == r && g.commits.contains(vk1.commit_certificates.spec_get(r)->Some_0) by {
        if let Input::CommitCertificate(x) = m { if r == q { assert(new.commits.contains(x)); } else { assert(vk0.commit_certificates.spec_get(r) is Some); } }
        else { assert(vk0.commit_certificates.spec_get(r) is Some); }
    }
}

/// A round certificate made of a commit certificate that was given.
proof fn lemma_commit_signed<Ctx: Context>(e: EnterRoundCertificate<Ctx>, x: ExtendedCommitCertificate<Ctx>, ty: RoundCertificateType, enter: Round, g: Given<Ctx>)
    requires from_commit::<Ctx>(Some(e), x, ty, enter), forall|i: int| 0 <= i < x.spec_votes().len() ==> g.votes.contains(#[trigger] x.spec_votes()[i]),
    ensures round_given::<Ctx>(e, x.height, g),
{
    let ss = e.certificate.round_signatures@;
    assert forall|i: int| 0 <= i < ss.len() implies signed_vote::<Ctx>(g, (#[trigger] ss[i]).vote_type, x.height, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature) by {
        assert(ss[i] == commit_sigs::<Ctx>(x)[i]);
        assert(g.votes.contains(x.spec_votes()[i]));
    }
}

/// A round certificate made of stored votes.
proof fn lemma_votes_signed<Ctx: Context>(e: EnterRoundCertificate<Ctx>, h: Ctx::Height, enter: Round, r: Round, ty: RoundCertificateType, kv: Seq<SignedVote<Ctx>>, g: Given<Ctx>)
    requires
        of_votes::<Ctx>(Some(e), h, enter, r, ty, kv),
        forall|i: int| 0 <= i < kv.len() ==> g.votes.contains(#[trigger] kv[i]) && kv[i].message.height == h && kv[i].message.round == r,
    ensures round_given::<Ctx>(e, h, g),
{
    let ss = e.certificate.round_signatures@;
    assert forall|i: int| 0 <= i < ss.len() implies signed_vote::<Ctx>(g, (#[trigger] ss[i]).vote_type, h, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature) by {
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] ss[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j]);
        assert(g.votes.contains(kv[j]));
    }
}

/// The round certificate after an input.
proof fn lemma_round_step<Ctx: Context>(a: Driver<Ctx>, m: Input<Ctx>, b: Driver<Ctx>, g: Given<Ctx>)
    requires
        a.wf(), b.wf(), b.round_state.height == a.round_state.height, refusal::<Ctx>(a, m) is None, kept::<Ctx>(a, m, b), stamped::<Ctx>(a, m, b),
        shows_given::<Ctx>(a, g), votes_given::<Ctx>(b.vote_keeper, g), whole::<Ctx>(g), covers::<Ctx>(g, brings::<Ctx>(a.me(), Call::Process(m, Ok(arbitrary())))),
    ensures b.round_certificate matches Some(e) ==> round_given::<Ctx>(e, b.round_state.height, g),
{
    let h = a.round_state.height;
    let r = a.round_state.round;
    let new = brings::<Ctx>(a.me(), Call::Process(m, Ok(arbitrary())));
    if b.round_certificate is Some && b.round_certificate != a.round_certificate {
        let e = b.round_certificate->Some_0;
        match m {
            Input::Vote(v) => {
                let q = v.message.round;
                lemma_stored_votes::<Ctx>(b, q);
                assert forall|i: int| 0 <= i < b.vote_keeper.kv(q).len() implies g.votes.contains(#[trigger] b.vote_keeper.kv(q)[i]) by {}
                if of_votes::<Ctx>(Some(e), h, q, q, RoundCertificateType::Skip, b.vote_keeper.kv(q)) {
                    lemma_votes_signed::<Ctx>(e, h, q, q, RoundCertificateType::Skip, b.vote_keeper.kv(q), g);
                } else {
                    lemma_votes_signed::<Ctx>(e, h, super::state_machine::state_machine::after(r), r, RoundCertificateType::Precommit, b.vote_keeper.kv(r), g);
                }
            },
            Input::CommitCertificate(x) => {
                assert(new.commits.contains(x));
                assert(g.commits.contains(x));
                lemma_commit_signed::<Ctx>(e, x, RoundCertificateType::Skip, x.round, g);
            },
            Input::PolkaCertificate(x) => {
                let ss = e.certificate.round_signatures@;
                assert forall|i: int| 0 <= i < ss.len() implies signed_vote::<Ctx>(g, (#[trigger] ss[i]).vote_type, h, e.certificate.round, ss[i].value_id, ss[i].address, ss[i].signature) by {
                    assert(ss[i] == polka_sigs::<Ctx>(x)[i]);
                    assert(x.spec_votes().contains(x.spec_votes()[i]));
                    assert(new.votes.contains(x.spec_votes()[i]));
                }
            },
            Input::TimeoutElapsed(_) => {
                lemma_stored_votes::<Ctx>(a, r);
                assert forall|i: int| 0 <= i < a.vote_keeper.kv(r).len() implies g.votes.contains(#[trigger] a.vote_keeper.kv(r)[i]) by {}
                let after_r = super::state_machine::state_machine::after(r);
                if of_votes::<Ctx>(Some(e), h, after_r, r, RoundCertificateType::Precommit, a.vote_keeper.kv(r)) {
                    lemma_votes_signed::<Ctx>(e, h, after_r, r, RoundCertificateType::Precommit, a.vote_keeper.kv(r), g);
                } else {
                    let x = a.vote_keeper.commit_certificates.spec_get(r)->Some_0;
                    assert(g.commits.contains(x));
                    assert(votes_in::<Ctx>(a.me(), a.vote_keeper, a.st()));
                    assert(x.height == h);
                    lemma_commit_signed::<Ctx>(e, x, RoundCertificateType::Precommit, after_r, g);
                }
            },
            _ => {},
        }
    }
}

/// The proposal keeper after a proposal.
proof fn lemma_proposals_step<Ctx: Context>(b: Driver<Ctx>, pk0: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, vk: VoteKeeper<Ctx>, p: SignedProposal<Ctx>, ok: Validity, g: Given<Ctx>)
    requires
        props_in::<Ctx>(b.me(), pk1, b.st()),
        proposal_kept::<Ctx>(pk0, pk1, p, ok), proposals_given::<Ctx>(pk0, g), evidence_given::<Ctx>(vk, pk0, g), g.proposals.contains(p),
    ensures proposals_given::<Ctx>(pk1, g), evidence_given::<Ctx>(vk, pk1, g),
{
    let q = p.message.round;
    let ps = pk0.props(q);
    let ps1 = pk1.props(q);
    lemma_place::<Ctx>(ps, p.message);
    assert forall|i: int| 0 <= i < ps1.len() implies g.proposals.contains((#[trigger] ps1[i]).0) by {
        if i < ps.len() { assert(ps1[i].0 == ps[i].0); assert(g.proposals.contains(pk0.props(q)[i].0)); }
    }
    assert forall|r: Round, i: int| 0 <= i < pk1.props(r).len() implies g.proposals.contains((#[trigger] pk1.props(r)[i]).0) by {
        if r != q { assert(pk1.props(r) == pk0.props(r)); assert(g.proposals.contains(pk0.props(r)[i].0)); }
    }
    if let StoreProposalResult::Equivocation { existing, conflicting } = stored_result::<Ctx>(ps, p, ok) {
        let kept = choose|kept: bool| evidence_added::<Ctx>(pk0.evidence, pk1.evidence, existing, conflicting, kept);
        assert(existing == ps1[0].0);
        assert(proposed_twice::<Ctx>((existing, conflicting), p.message.validator_address)) by {
            lemma_place::<Ctx>(ps1, p.message);
            let j = place::<Ctx>(ps1, p.message);
            let j0 = place::<Ctx>(ps, p.message);
            assert(ps1[if j0 >= 0 { j0 } else { ps.len() as int }].0.message == p.message);
            assert(ps1[j].0.message == p.message);
            assert(prop_in::<Ctx>(b.me(), b.st(), pk1.props(q)[j].0.message, pk1.props(q)[j].1 == Validity::Valid));
            assert(prop_in::<Ctx>(b.me(), b.st(), pk1.props(q)[0].0.message, pk1.props(q)[0].1 == Validity::Valid));
        }
        assert forall|a: Ctx::Address, i: int| 0 <= i < pk1.evidence.pairs(a).len() implies ({
            let x = #[trigger] pk1.evidence.pairs(a)[i];
            (g.recorded.contains(x.0) && g.recorded.contains(x.1)) || (g.proposals.contains(x.0) && g.proposals.contains(x.1) && proposed_twice::<Ctx>(x, a))
        }) by {
            if i < pk0.evidence.pairs(a).len() { assert(pk1.evidence.pairs(a)[i] == pk0.evidence.pairs(a)[i]); }
        }
    }
}

/// One call.
proof fn lemma_given_step<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>, g: Given<Ctx>)
    requires did::<Ctx>(a, k, b), shows_given::<Ctx>(a, g), covers::<Ctx>(g, brings::<Ctx>(a.me(), k)), whole::<Ctx>(g),
    ensures shows_given::<Ctx>(b, g),
{
    let new = brings::<Ctx>(a.me(), k);
    match k {
        Call::Process(m, r) => {
            if refusal::<Ctx>(a, m) is None {
                assert(b.round_state.height == a.round_state.height) by { assert(b.me() == a.me()); }
                assert(b.vote_keeper.vals() == a.vote_keeper.vals()) by { assert(b.validator_set == a.validator_set); }
                if m is Vote || m is CommitCertificate || m is PolkaCertificate { lemma_votes_step::<Ctx>(a, m, b, g); }
                lemma_round_step::<Ctx>(a, m, b, g);
                if let Input::Proposal(p, ok) = m {
                    assert(new.proposals.contains(p));
                    lemma_proposals_step::<Ctx>(b, a.proposal_keeper, b.proposal_keeper, a.vote_keeper, p, ok, g);
                }
            }
        },
        Call::CompareVote(v, r) => {
            assert(new.compared.contains(v));
            let q = v.message.round;
            lemma_stored_votes::<Ctx>(a, q);
            lemma_idx::<Ctx>(a.vote_keeper.kv(q), v.message.typ, v.message.validator_address);
            lemma_same_kept::<Ctx>(a, b, g);
            assert forall|x: Ctx::Address, i: int| 0 <= i < b.vote_keeper.evidence.pairs(x).len() implies ({
                let y = #[trigger] b.vote_keeper.evidence.pairs(x)[i];
                (g.votes.contains(y.0) || g.compared.contains(y.0)) && (g.votes.contains(y.1) || g.compared.contains(y.1)) && equivocates::<Ctx>(y, x)
            }) by {
                if i < a.vote_keeper.evidence.pairs(x).len() { assert(b.vote_keeper.evidence.pairs(x)[i] == a.vote_keeper.evidence.pairs(x)[i]); }
            }
        },
        Call::RecordProposals(x, y, r) => {
            assert(new.recorded.contains(x) && new.recorded.contains(y));
            lemma_same_kept::<Ctx>(a, b, g);
            assert forall|w: Ctx::Address, i: int| 0 <= i < b.proposal_keeper.evidence.pairs(w).len() implies ({
                let z = #[trigger] b.proposal_keeper.evidence.pairs(w)[i];
                (g.recorded.contains(z.0) && g.recorded.contains(z.1)) || (g.proposals.contains(z.0) && g.proposals.contains(z.1) && proposed_twice::<Ctx>(z, w))
            }) by {
                if i < a.proposal_keeper.evidence.pairs(w).len() { assert(b.proposal_keeper.evidence.pairs(w)[i] == a.proposal_keeper.evidence.pairs(w)[i]); }
            }
        },
        Call::TakeVoteEvidence(_) => { lemma_same_kept::<Ctx>(a, b, g); },
        Call::TakeProposalEvidence(_) => { lemma_same_kept::<Ctx>(a, b, g); },
    }
}

/// The calls about evidence leave everything else as it was.
proof fn lemma_same_kept<Ctx: Context>(a: Driver<Ctx>, b: Driver<Ctx>, g: Given<Ctx>)
    requires
        shows_given::<Ctx>(a, g), b.round_state == a.round_state, b.round_certificate == a.round_certificate, b.vote_keeper.validator_set == a.vote_keeper.validator_set,
        b.vote_keeper.per_round == a.vote_keeper.per_round, b.vote_keeper.commit_certificates == a.vote_keeper.commit_certificates, b.proposal_keeper.per_round == a.proposal_keeper.per_round,
    ensures
        votes_given::<Ctx>(b.vote_keeper, g), commits_given::<Ctx>(b.vote_keeper, g), proposals_given::<Ctx>(b.proposal_keeper, g),
        forall|r: Round| (#[trigger] b.vote_keeper.polka(r)) matches Some(c) ==> polka_given::<Ctx>(c, b.round_state.height, r, b.vote_keeper.vals(), g),
        b.round_certificate matches Some(e) ==> round_given::<Ctx>(e, b.round_state.height, g),
{
    assert forall|r: Round| #[trigger] b.vote_keeper.kv(r) == a.vote_keeper.kv(r) by {}
    assert forall|r: Round| #[trigger] b.vote_keeper.polka(r) == a.vote_keeper.polka(r) by {}
    assert forall|r: Round| #[trigger] b.proposal_keeper.props(r) == a.proposal_keeper.props(r) by {}
    assert(b.vote_keeper.vals() == a.vote_keeper.vals());
}

/// A certificate comes with its votes.
proof fn lemma_whole<Ctx: Context>(r: Run<Ctx>, n: int)
    ensures whole::<Ctx>(given_by::<Ctx>(r, n)),
{
    let g = given_by::<Ctx>(r, n);
    assert forall|x: ExtendedCommitCertificate<Ctx>, i: int| #[trigger] g.commits.contains(x) && 0 <= i < x.spec_votes().len() implies g.votes.contains(#[trigger] x.spec_votes()[i]) by {
        let j = choose|j: int| 0 <= j < n && (#[trigger] brought_at::<Ctx>(r, j)).commits.contains(x);
        assert(x.spec_votes().contains(x.spec_votes()[i]));
        assert(brought_at::<Ctx>(r, j).votes.contains(x.spec_votes()[i]));
    }
}

// Preserve the configuration independently of which messages were kept.
proof fn lemma_config<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>)
    requires did::<Ctx>(a, k, b),
    ensures b.me() == a.me(),
{
}

proof fn lemma_given_after<Ctx: Context>(m: Machine<Ctx>, n: int)
    requires m.ok(), 0 <= n < m.run@.at.len(),
    ensures shows_given::<Ctx>(m.run@.at[n], given_by::<Ctx>(m.run@, n)), m.run@.at[n].me() == m.run@.at[0].me(),
    decreases n,
{
    hide(did);
    let r = m.run@;
    let g = given_by::<Ctx>(r, n);
    if n > 0 {
        let g0 = given_by::<Ctx>(r, n - 1);
        lemma_given_after::<Ctx>(m, n - 1);
        assert(did::<Ctx>(r.at[n - 1], r.calls[n - 1], r.at[n - 1 + 1]));
        let new = brought_at::<Ctx>(r, n - 1);
        assert(covers::<Ctx>(g, g0));
        assert(covers::<Ctx>(g, new));
        lemma_more_given::<Ctx>(r.at[n - 1], g0, g);
        lemma_whole::<Ctx>(r, n);
        lemma_config::<Ctx>(r.at[n - 1], r.calls[n - 1], r.at[n]);
        lemma_given_step::<Ctx>(r.at[n - 1], r.calls[n - 1], r.at[n], g);
    } else {
        let d = r.at[0];
        assert(nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper));
        assert forall|q: Round| (#[trigger] d.vote_keeper.kv(q)).len() == 0 by {}
        assert forall|q: Round| (#[trigger] d.proposal_keeper.props(q)).len() == 0 by {}
    }
}

/// Whatever calls were made of a machine, it shows only what they brought.
pub proof fn lemma_shows_only_given<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(),
    ensures shows_only_given::<Ctx>(m),
{
    lemma_given_after::<Ctx>(m, m.run@.calls.len() as int);
    assert(m.run@.at.last() == m.driver);
}

} // verus!
