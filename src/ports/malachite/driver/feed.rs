//! Feeding the state machine: what `apply_input` does to the driver and its log, and that nothing is left behind.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, two_thirds};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::{Output as RoundOutput, out_v, schedule_v};
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::output::*;
use super::error::Error;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::driver::Driver;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, one_correct, total, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label};
use crate::protocol::Tendermint::ghost_log::{Tm, state_of, outs, ins, rules, log_ok, record};
use crate::protocol::ghost_log_handle::GLog;

verus! {

/// What the state machine makes of an input here.
pub open spec fn next_here<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>) -> Next<Ctx> {
    next_of::<Ctx>(d0.round_state, d0.address, d0.proposer->Some_0, d.0, d.1)
}

/// `apply_input`, for every input: with a proposer who is a validator the state machine's transition is taken, whole;
/// without one nothing changes.
pub open spec fn fed<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, d: Due<Ctx>, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>) -> bool {
    if !d0.live() { r == Err::<Option<RoundOutput<Ctx>>, Error<Ctx>>(no_proposer::<Ctx>(d0)) && d1 == d0 } else {
        let nx = next_here::<Ctx>(d0, d);
        &&& r == Ok::<Option<RoundOutput<Ctx>>, Error<Ctx>>(nx.out)
        &&& d1.round_state == (RoundState::<Ctx> { scheduled_timeouts: d1.round_state.scheduled_timeouts, ..nx.s })
        &&& timers_v(d1.round_state.scheduled_timeouts) == nx.timers
        &&& d1.pending_inputs@ == (if nx.s.step != d0.round_state.step && nx.s.step != Step::Unstarted {
                mux_step::<Ctx>(d0.vote_keeper, d0.proposal_keeper, d1.round_state, d.0)
            } else { d0.pending_inputs@ })
        &&& d1 == (Driver::<Ctx> { round_state: d1.round_state, pending_inputs: d1.pending_inputs, log: d1.log, ..d0 })
    }
}

/// When `apply_input` does not panic.
pub open spec fn no_panic<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>) -> bool { d0.live() ==> applies::<Ctx>(d0.round_state, d.0, d.1) }

/// The driver is entitled to the input.
pub open spec fn may<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>, peer: bool) -> bool {
    d0.live() ==> {
        &&& entitled::<Ctx>(d0.me(), d0.st(), d)
        &&& !peer && d.1 is ProposalAndPrecommitValue ==> grounded::<Ctx>(d0.me(), d0.st(), d)
        &&& d.1 is NewRound ==> d.0 == d0.round_state.round && d0.proposer->Some_0 == (d0.me().proposer)(d0.st().round)
    }
}

/// The input did something.
pub open spec fn acted<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>) -> bool { d0.live() && acts::<Ctx>(d0.round_state, next_here::<Ctx>(d0, d)) }

/// The rule the input was, if it did something.
pub open spec fn step_rules<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>, peer: bool) -> Seq<Label<Sh<Ctx>>> {
    if acted::<Ctx>(d0, d) { seq![rule_of::<Ctx>(d0.me(), d0.st(), d, peer)] } else { Seq::empty() }
}

/// Nothing new was received.
pub open spec fn no_news<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>) -> bool {
    d1.st().votes == d0.st().votes && d1.st().props == d0.st().props
}

/// The log of a driver entitled to its input records the input's rule, and all that the rule hands out.
pub open spec fn noted<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, d: Due<Ctx>, peer: bool, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>) -> bool {
    &&& d1.held() && stays::<Ctx>(d0, d1) && no_news::<Ctx>(d0, d1)
    &&& d1.followed() == d0.followed() + step_rules::<Ctx>(d0, d, peer)
    &&& d1.heard() == d0.heard()
    &&& d1.handed() == d0.handed() + (match r { Ok(o) => flat::<Ctx>(o), Err(_) => Seq::empty() })
    &&& r matches Ok(Some(o)) ==> liftable::<Ctx>(d1, o)
}

// ---------------------------------------------------------------
// Outputs
// ---------------------------------------------------------------

/// The driver has not cast this vote, nor another in its place.
pub open spec fn castable<Ctx: Context>(d: Driver<Ctx>, v: Vote<Ctx>) -> bool {
    let rs = d.round_state;
    let before = |last: Option<Vote<Ctx>>| last matches Some(x) ==> rv(x.round) < rv(v.round);
    &&& v.validator_address == d.address && v.height == rs.height && v.round == rs.round && v.extension is None
    &&& match v.typ {
        VoteType::Prevote => rank(rs.step) >= 2 && before(d.last_prevote),
        VoteType::Precommit => {
            &&& rank(rs.step) >= 3 && before(d.last_precommit)
            &&& v.value matches NilOrVal::Val(id) ==> (rs.valid matches Some(x) && x.value.spec_id() == id)
        },
    }
}

pub open spec fn liftable<Ctx: Context>(d: Driver<Ctx>, o: RoundOutput<Ctx>) -> bool {
    match o {
        RoundOutput::Vote(v) => castable::<Ctx>(d, v),
        RoundOutput::ScheduleTimeout(x) => x.kind == TimeoutKind::Propose || x.kind == TimeoutKind::Prevote || x.kind == TimeoutKind::Precommit,
        RoundOutput::GetValueAndScheduleTimeout(h, r, x) => h == d.round_state.height && x == (Timeout { kind: TimeoutKind::Propose, round: r }),
        _ => true,
    }
}

/// What the driver makes of a state machine's output says what the rule handed out.
pub proof fn lemma_raise<Ctx: Context>(d: Driver<Ctx>, o: RoundOutput<Ctx>)
    requires liftable::<Ctx>(d, o),
    ensures raise_all::<Ctx>(d.round_state.height, out_v::<Ctx>(o)) == (match o {
        RoundOutput::NewRound(r) => seq![Output::<Ctx>::NewRound(d.round_state.height, r)],
        RoundOutput::Proposal(p) => seq![Output::<Ctx>::Propose(p)],
        RoundOutput::Vote(v) => seq![Output::<Ctx>::Vote(v)],
        RoundOutput::ScheduleTimeout(x) => seq![Output::<Ctx>::ScheduleTimeout(x)],
        RoundOutput::GetValueAndScheduleTimeout(h, r, x) => seq![Output::<Ctx>::ScheduleTimeout(x), Output::<Ctx>::GetValue(h, r, x)],
        RoundOutput::Decision(r, p) => seq![Output::<Ctx>::Decide(r, p)],
    }),
        exactly::<Ctx>(d.round_state.height, raise_all::<Ctx>(d.round_state.height, out_v::<Ctx>(o)), out_v::<Ctx>(o)),
{
    let h = d.round_state.height;
    let a = raise_all::<Ctx>(h, out_v::<Ctx>(o));
    match o {
        RoundOutput::NewRound(r) => { assert(a =~= seq![Output::<Ctx>::NewRound(h, r)]); },
        RoundOutput::Proposal(p) => { assert(a =~= seq![Output::<Ctx>::Propose(p)]); },
        RoundOutput::Vote(v) => { assert(a =~= seq![Output::<Ctx>::Vote(v)]); },
        RoundOutput::ScheduleTimeout(x) => { assert(a =~= seq![Output::<Ctx>::ScheduleTimeout(x)]); },
        RoundOutput::GetValueAndScheduleTimeout(g, r, x) => { assert(a =~= seq![Output::<Ctx>::ScheduleTimeout(x), Output::<Ctx>::GetValue(g, r, x)]); },
        RoundOutput::Decision(r, p) => { assert(a =~= seq![Output::<Ctx>::Decide(r, p)]); },
    }
    assert(lower_all::<Ctx>(a) =~= out_v::<Ctx>(o));
}

// ---------------------------------------------------------------
// The log's part of `apply_input`
// ---------------------------------------------------------------

pub proof fn lemma_may_no_panic<Ctx: Context>(d0: Driver<Ctx>, d: Due<Ctx>, peer: bool)
    requires d0.held(), may::<Ctx>(d0, d, peer),
    ensures no_panic::<Ctx>(d0, d),
{
}

/// Records the input's rule, and shows that the driver agrees with its log again.
pub proof fn note<Ctx: Context>(tracked g: &mut GLog<Tm<Sh<Ctx>>>, d0: Driver<Ctx>, d1: Driver<Ctx>, d: Due<Ctx>, peer: bool)
    requires
        d0.held(), may::<Ctx>(d0, d, peer), d0.live(), d1.log@ == *old(g), d1.log@ == d0.log@,
        fed::<Ctx>(d0, d1, d, Ok(next_here::<Ctx>(d0, d).out)),
    ensures
        forall|d2: Driver<Ctx>| (#[trigger] d2.log@) == *g && d2 == (Driver::<Ctx> { log: d2.log, ..d1 }) ==> noted::<Ctx>(d0, d2, d, peer, Ok(next_here::<Ctx>(d0, d).out)),
{
    let c = d0.me();
    let s = d0.st();
    let rs = d0.round_state;
    let nx = next_here::<Ctx>(d0, d);
    let post = post_of::<Ctx>(s, d, nx);
    lemma_input_is_rule::<Ctx>(c, s, rs, d0.proposer->Some_0, d, peer);
    if acts::<Ctx>(rs, nx) {
        record::<Sh<Ctx>>(g, c, rule_of::<Ctx>(c, s, d, peer), post, flat::<Ctx>(nx.out));
    }
    let s1 = state_of::<Sh<Ctx>>(*g);
    assert(acts::<Ctx>(rs, nx) ==> s1 == post);
    if acts::<Ctx>(rs, nx) { lemma_rule_sane::<Sh<Ctx>>(c, s, rule_of::<Ctx>(c, s, d, peer), post, flat::<Ctx>(nx.out), d0.handed()); }
    let rs1 = d1.round_state;
    assert(same::<Ctx>(rs1, s1));
    assert(more::<Sh<Ctx>>(s, s1));
    lemma_votes_more::<Ctx>(c, d0.vote_keeper, s, s1);
    lemma_props_more::<Ctx>(c, d0.proposal_keeper, s, s1);
    if let Some(e) = d0.round_certificate { lemma_justifies_more::<Ctx>(c, s, s1, e); }
    assert forall|j: int| 0 <= j < d1.pending_inputs@.len() implies grounded::<Ctx>(c, s1, #[trigger] d1.pending_inputs@[j]) by {
        if nx.s.step != rs.step && nx.s.step != Step::Unstarted {
            lemma_step_grounded::<Ctx>(c, d0.vote_keeper, d0.proposal_keeper, rs1, s1, d.0);
        } else {
            lemma_grounded_more::<Ctx>(c, s, s1, d0.pending_inputs@[j]);
        }
    }
    assert(d0.followed() + Seq::<Label<Sh<Ctx>>>::empty() =~= d0.followed());
    assert(d0.handed() + Seq::<t::Out<Sh<Ctx>>>::empty() =~= d0.handed());
    assert(d0.followed().push(rule_of::<Ctx>(c, s, d, peer)) =~= d0.followed() + seq![rule_of::<Ctx>(c, s, d, peer)]);
    assert forall|d2: Driver<Ctx>| (#[trigger] d2.log@) == *g && d2 == (Driver::<Ctx> { log: d2.log, ..d1 }) implies noted::<Ctx>(d0, d2, d, peer, Ok(nx.out)) by {
        assert(d2.me() == c);
        assert(d2.st() == s1);
        lemma_certificates_more::<Ctx>(d0, d2);
        assert(d2.held());
        if let Some(o) = nx.out { assert(liftable::<Ctx>(d2, o)); }
    }
}

// ---------------------------------------------------------------
// The keepers' part
// ---------------------------------------------------------------

/// Receiving more leaves the driver in agreement with its log.
pub proof fn lemma_grow_held<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    requires
        d0.held(), d1 == (Driver::<Ctx> { log: d1.log, ..d0 }), log_ok::<Sh<Ctx>>(d1.log@, d0.me()), more::<Sh<Ctx>>(d0.st(), d1.st()),
        d1.st() == (Node::<Sh<Ctx>> { votes: d1.st().votes, props: d1.st().props, ..d0.st() }), d1.handed() == d0.handed(),
    ensures d1.held(), d1.me() == d0.me(),
{
    let c = d0.me();
    lemma_votes_more::<Ctx>(c, d0.vote_keeper, d0.st(), d1.st());
    lemma_props_more::<Ctx>(c, d0.proposal_keeper, d0.st(), d1.st());
    lemma_certificates_more::<Ctx>(d0, d1);
    if let Some(e) = d0.round_certificate { lemma_justifies_more::<Ctx>(c, d0.st(), d1.st(), e); }
    assert forall|j: int| 0 <= j < d1.pending_inputs@.len() implies grounded::<Ctx>(c, d1.st(), #[trigger] d1.pending_inputs@[j]) by {
        lemma_grounded_more::<Ctx>(c, d0.st(), d1.st(), d0.pending_inputs@[j]);
    }
}

/// Records votes as received.
pub proof fn receive_votes<Ctx: Context>(tracked g: &mut GLog<Tm<Sh<Ctx>>>, c: Me<Sh<Ctx>>, vs: Seq<SignedVote<Ctx>>)
    requires log_ok::<Sh<Ctx>>(*old(g), c),
    ensures
        log_ok::<Sh<Ctx>>(*g, c), old(g)@.is_prefix_of(g@),
        state_of::<Sh<Ctx>>(*g) == (Node::<Sh<Ctx>> { votes: state_of::<Sh<Ctx>>(*g).votes, ..state_of::<Sh<Ctx>>(*old(g)) }),
        more::<Sh<Ctx>>(state_of::<Sh<Ctx>>(*old(g)), state_of::<Sh<Ctx>>(*g)),
        forall|i: int| 0 <= i < vs.len() ==> state_of::<Sh<Ctx>>(*g).votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message)),
        outs::<Sh<Ctx>>(g@) == outs::<Sh<Ctx>>(old(g)@),
        ins::<Sh<Ctx>>(g@) == ins::<Sh<Ctx>>(old(g)@) + vs.map_values(|v: SignedVote<Ctx>| t::Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v.message))),
        rules::<Sh<Ctx>>(g@) == rules::<Sh<Ctx>>(old(g)@) + receives::<Ctx>(vs),
    decreases vs.len(),
{
    let f = |v: SignedVote<Ctx>| t::Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v.message));
    let g0 = *g;
    if vs.len() > 0 {
        let d = vs.drop_last();
        receive_votes::<Ctx>(g, c, d);
        let g1 = *g;
        let s = state_of::<Sh<Ctx>>(*g);
        let v = vote_v::<Ctx>(vs.last().message);
        let l = Label::<Sh<Ctx>>::ReceiveVote(v);
        record::<Sh<Ctx>>(g, c, l, Node { votes: s.votes.insert(v), ..s }, Seq::empty());
        assert forall|i: int| 0 <= i < vs.len() implies state_of::<Sh<Ctx>>(*g).votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message)) by {
            if i < d.len() { assert(d[i] == vs[i]); }
        }
        assert(outs::<Sh<Ctx>>(g@) =~= outs::<Sh<Ctx>>(g0@));
        assert(ins::<Sh<Ctx>>(g@) =~= ins::<Sh<Ctx>>(g0@) + vs.map_values(f)) by {
            assert(ins::<Sh<Ctx>>(g@) == ins::<Sh<Ctx>>(g1@) + seq![t::Msg::<Sh<Ctx>>::Vote(v)]);
            assert(vs.map_values(f) =~= d.map_values(f).push(f(vs.last())));
        }
        assert(rules::<Sh<Ctx>>(g@) =~= rules::<Sh<Ctx>>(g0@) + receives::<Ctx>(vs)) by {
            assert(receives::<Ctx>(vs) =~= receives::<Ctx>(d).push(l));
        }
    } else {
        assert(ins::<Sh<Ctx>>(g@) =~= ins::<Sh<Ctx>>(g0@) + vs.map_values(f));
        assert(rules::<Sh<Ctx>>(g@) =~= rules::<Sh<Ctx>>(g0@) + receives::<Ctx>(vs));
    }
}

/// A certificate's votes are votes it brought, or were there.
pub proof fn lemma_pour<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>)
    requires one_each::<Ctx>(kv),
    ensures
        one_each::<Ctx>(pour::<Ctx>(vals, kv, vs)),
        forall|i: int| 0 <= i < pour::<Ctx>(vals, kv, vs).len() ==> vs.contains(#[trigger] pour::<Ctx>(vals, kv, vs)[i]) || kv.contains(pour::<Ctx>(vals, kv, vs)[i]),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        let k = pour::<Ctx>(vals, kv, d);
        lemma_pour::<Ctx>(vals, kv, d);
        lemma_added::<Ctx>(k, vs.last(), true);
        let k1 = pour::<Ctx>(vals, kv, vs);
        assert forall|i: int| 0 <= i < k1.len() implies vs.contains(#[trigger] k1[i]) || kv.contains(k1[i]) by {
            let x = k1[i];
            if x == vs.last() { assert(vs[vs.len() - 1] == x); } else {
                assert(k.contains(x));
                let j = choose|j: int| 0 <= j < k.len() && k[j] == x;
                assert(d.contains(k[j]) || kv.contains(k[j]));
                if d.contains(x) { let m = choose|m: int| 0 <= m < d.len() && d[m] == x; assert(vs[m] == x); }
            }
        }
    }
}

/// Each validator's vote in a certificate is counted for what it says.
proof fn lemma_pour_casts<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address)
    requires
        one_each::<Ctx>(kv), member(vals, a), forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]).message.typ == k && vs[i].message.value == id,
        exists|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a,
    ensures casts::<Ctx>(pour::<Ctx>(vals, kv, vs), k, id)(a),
    decreases vs.len(),
{
    let d = vs.drop_last();
    lemma_pour::<Ctx>(vals, kv, d);
    lemma_added::<Ctx>(pour::<Ctx>(vals, kv, d), vs.last(), true);
    assert(vs[vs.len() - 1] == vs.last());
    if vs.last().message.validator_address != a {
        let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).message.validator_address == a;
        assert(d[i] == vs[i]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).message.typ == k && d[i].message.value == id by { assert(d[i] == vs[i]); }
        lemma_pour_casts::<Ctx>(vals, kv, d, k, id, a);
    }
}

/// The vote that completes a polka is one of the certificate's.
proof fn lemma_completes<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, vs: Seq<SignedVote<Ctx>>)
    ensures completes::<Ctx>(vals, kv, vs) matches Some((v, _)) ==> vs.contains(v),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        lemma_completes::<Ctx>(vals, kv, d);
        if let Some((v, _)) = completes::<Ctx>(vals, kv, d) {
            let i = choose|i: int| 0 <= i < d.len() && d[i] == v;
            assert(vs[i] == v);
        } else {
            assert(vs[vs.len() - 1] == vs.last());
        }
    }
}

/// A checked polka certificate that was taken in is a polka among the stored votes, and the keeper has a certificate of it.
pub proof fn lemma_polka_kept<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, x: PolkaCertificate<Ctx>)
    requires vk0.wf(), poured::<Ctx>(vk0, vk1, x.round, x.spec_votes()), quorum(vk0.vals(), polka_signers::<Ctx>(x)),
    ensures
        reached::<Ctx>(vk1, x.round, VoteType::Prevote, NilOrVal::Val(x.value_id)), vk1.polka(x.round) is Some,
        vk0.polka(x.round) is None ==> vk1.polka(x.round)->Some_0.value_id == x.value_id,
{
    let (r, vs, vals, id) = (x.round, x.spec_votes(), vk0.vals(), NilOrVal::Val(x.value_id));
    vk0.lemma_kv(r);
    let kv1 = vk1.kv(r);
    assert(kv1 == pour::<Ctx>(vals, vk0.kv(r), vs) && vk1.vals() == vals);
    assert forall|i: int| 0 <= i < vals.len() && polka_signers::<Ctx>(x)((#[trigger] vals[i]).0) implies casts::<Ctx>(kv1, VoteType::Prevote, id)(vals[i].0) by {
        let a = vals[i].0;
        let j = choose|j: int| 0 <= j < x.polka_signatures@.len() && (#[trigger] x.polka_signatures@[j]).address == a;
        assert(vs[j].message.validator_address == a);
        lemma_pour_casts::<Ctx>(vals, vk0.kv(r), vs, VoteType::Prevote, id, a);
    }
    lemma_power_mono(vals, polka_signers::<Ctx>(x), casts::<Ctx>(kv1, VoteType::Prevote, id));
    assert(two_thirds(vals, tally::<Ctx>(vals, kv1, VoteType::Prevote, id)));
    if kv1.len() == 0 { lemma_power_none(vals, casts::<Ctx>(kv1, VoteType::Prevote, id)); }
    lemma_completes::<Ctx>(vals, vk0.kv(r), vs);
    if vk0.polka(r) is None {
        let (v, k) = completes::<Ctx>(vals, vk0.kv(r), vs)->Some_0;
        let j = choose|j: int| 0 <= j < vs.len() && vs[j] == v;
        assert(vs[j].message.value == id);
    }
}

/// The keeper still holds received votes only, after a received certificate's.
pub proof fn lemma_votes_in_pour<Ctx: Context>(c: Me<Sh<Ctx>>, vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, s: Node<Sh<Ctx>>, r: Round, vs: Seq<SignedVote<Ctx>>)
    requires
        votes_in::<Ctx>(c, vk0, s), poured::<Ctx>(vk0, vk1, r, vs), r != Round::Nil,
        forall|i: int| 0 <= i < vs.len() ==> s.votes.contains(#[trigger] vote_v::<Ctx>(vs[i].message)) && vs[i].message.height == c.height,
        forall|q: Round| (#[trigger] vk1.commit_certificates.spec_get(q)) is Some ==> vk0.commit_certificates.spec_get(q) == vk1.commit_certificates.spec_get(q) || ({
            let x = vk1.commit_certificates.spec_get(q)->Some_0;
            x.height == c.height && q != Round::Nil && n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, t::Kind::Precommit, c.height, rv(q), Some(x.value_id))
        }),
    ensures votes_in::<Ctx>(c, vk1, s),
{
    vk0.lemma_kv(r);
    lemma_pour::<Ctx>(vk0.vals(), vk0.kv(r), vs);
    assert(vk1.kv(Round::Nil) == vk0.kv(Round::Nil));
    assert forall|q: Round, i: int| 0 <= i < vk1.kv(q).len() implies {
        let v = (#[trigger] vk1.kv(q)[i]).message;
        v.height == c.height && s.votes.contains(vote_v::<Ctx>(v))
    } by {
        let x = vk1.kv(q)[i];
        if q == r {
            assert(x == pour::<Ctx>(vk0.vals(), vk0.kv(r), vs)[i]);
            if vs.contains(x) {
                let j = choose|j: int| 0 <= j < vs.len() && vs[j] == x;
                assert(s.votes.contains(vote_v::<Ctx>(vs[j].message)));
            } else {
                let j = choose|j: int| 0 <= j < vk0.kv(r).len() && vk0.kv(r)[j] == x;
                assert(vk0.kv(r)[j].message.height == c.height);
            }
        } else {
            assert(vk1.kv(q) == vk0.kv(q));
            assert(vk0.kv(q)[i].message.height == c.height);
        }
    }
}

/// A checked certificate's received votes are a quorum.
pub proof fn lemma_signers<Ctx: Context>(c: Me<Sh<Ctx>>, s: Node<Sh<Ctx>>, p: spec_fn(Ctx::Address) -> bool, k: t::Kind, r: int, id: ValueId<Ctx>)
    requires quorum(c.vals, p), forall|a: Ctx::Address| #[trigger] p(a) ==> s.votes.contains(n::mkvote::<Sh<Ctx>>(k, c.height, r, Some(id), a)),
    ensures
        n::has_quorum::<Sh<Ctx>>(c.vals, s.votes, k, c.height, r, Some(id)),
        n::has_any::<Sh<Ctx>>(c.vals, s.votes, k, c.height, r),
        n::has_skip::<Sh<Ctx>>(c.vals, s.votes, c.height, r),
        one_correct(c.vals, p),
{
    lemma_power_mono(c.vals, p, n::voters::<Sh<Ctx>>(s.votes, k, c.height, r, Some(id)));
    lemma_power_mono(c.vals, p, n::any_voters::<Sh<Ctx>>(s.votes, k, c.height, r));
    lemma_power_mono(c.vals, p, n::round_voters::<Sh<Ctx>>(s.votes, c.height, r));
}

// ---------------------------------------------------------------
// Nothing is left behind
// ---------------------------------------------------------------

pub open spec fn one<Ctx: Context>(d: Due<Ctx>) -> Todo<Ctx> { ISet::empty().insert(d) }

/// Past the propose step, a step change finds no decision and no round change.
pub proof fn lemma_mux_quiet<Ctx: Context>(vk: VoteKeeper<Ctx>, pk: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, r: Round)
    requires rs.step != Step::Propose,
    ensures forall|x: Due<Ctx>| #[trigger] mux_step::<Ctx>(vk, pk, rs, r).contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
{
    let ps = pk.props(r);
    let a = mux_all::<Ctx>(vk, pk, rs, r, ps);
    let b = non_value::<Ctx>(vk, r);
    lemma_mux_all::<Ctx>(vk, pk, rs, r, ps);
    assert forall|x: Due<Ctx>| #[trigger] mux_step::<Ctx>(vk, pk, rs, r).contains(x) implies !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound) by {
        let j = choose|j: int| 0 <= j < mux_step::<Ctx>(vk, pk, rs, r).len() && mux_step::<Ctx>(vk, pk, rs, r)[j] == x;
        if j < a.len() {
            assert(a[j] == x);
            let i = choose|i: int| 0 <= i < ps.len() && #[trigger] mux_each::<Ctx>(vk, pk, rs, r, ps[i]) == Some(a[j]);
        } else {
            assert(x == mux_threshold::<Ctx>(pk, rs, b[j - a.len()], r));
        }
    }
}

/// `rest`, and what the driver found since.
pub open spec fn with_pending<Ctx: Context>(rest: Todo<Ctx>, d: Driver<Ctx>) -> Todo<Ctx> { rest.union(todo_of::<Ctx>(d.pending_inputs@)) }

/// Feeding the input `d` settles it.
pub proof fn lemma_feed_owes<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, d: Due<Ctx>, peer: bool, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>, l: Todo<Ctx>, rest: Todo<Ctx>, z: Past<Ctx>)
    requires
        d0.held(), may::<Ctx>(d0, d, peer), fed::<Ctx>(d0, d1, d, r), noted::<Ctx>(d0, d1, d, peer, r), d0.owes(l, z), d0.proposer is Some || !d0.orderly@,
        forall|x: Due<Ctx>| #[trigger] l.contains(x) ==> x == d || with_pending::<Ctx>(rest, d0).contains(x),
        forall|x: Due<Ctx>| #[trigger] d0.pending_inputs@.contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
        d.1 is TimeoutPrevote ==> d0.pending_inputs@.len() == 0,
    ensures d1.owes(with_pending::<Ctx>(rest, d1), z),
{
    if no_split::<Sh<Ctx>>(d1.me(), d1.st()) {
        let c = d0.me();
        lemma_fair_less::<Sh<Ctx>>(c, d0.st(), d1.st());
    }
    if d0.live() && no_split::<Sh<Ctx>>(d1.me(), d1.st()) {
        let c = d0.me();
        let pend = todo_of::<Ctx>(d0.pending_inputs@);
        let l2 = with_pending::<Ctx>(rest, d1);
        lemma_fed::<Ctx>(c, d0.vote_keeper, d0.proposal_keeper, d0.round_state, d0.st(), d0.proposer->Some_0, d, d1.round_state, rest, pend, l, l2, Some(z));
    }
}

} // verus!
