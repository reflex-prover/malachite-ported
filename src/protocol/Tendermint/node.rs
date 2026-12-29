//! One correct process of Algorithm 1 at one height: its state, and its rules. Each rule names the paper's lines.
//!
//! What differs from the page is only how a process and its host split the work, and is listed in
//! `docs/ghost-log/malachite/spec.md`: `StartRound` is two steps (the process announces the round, the host tells it to
//! start it: `Step::Unstarted` is the time between them); `getValue()` is a question to the host and its answer; a
//! message comes with the application's verdict `valid(v)`; and one rule is added, `DecideFromPeer`: a decided value may come from a peer.
use vstd::prelude::*;
use super::types::*;

verus! {

#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Step { Unstarted, Propose, Prevote, Precommit, Commit }

/// The step's place in a round (`step_p >= prevote` in the paper).
pub open spec fn rank(s: Step) -> int {
    match s { Step::Unstarted => 0, Step::Propose => 1, Step::Prevote => 2, Step::Precommit => 3, Step::Commit => 4 }
}

#[verifier::reject_recursive_types(D)]
pub struct Node<D: Dom> {
    pub round: int,
    pub step: Step,
    pub locked: Option<At<D>>,
    pub valid: Option<At<D>>,
    pub decision: Option<At<D>>,
    /// The host was asked for a value for this round and has not answered.
    pub asked: bool,
    /// The timers started in this round ("for the first time" in L34 and L47).
    pub timers: ISet<Clock>,
    /// The votes received.
    pub votes: ISet<Vote<D>>,
    /// The proposals received, each with the verdict `valid(v)` that came with it.
    pub props: ISet<(Prop<D>, bool)>,
}

/// What a process knows from the start.
#[verifier::reject_recursive_types(D)]
pub struct Me<D: Dom> {
    pub addr: D::Addr,
    pub height: D::Height,
    pub vals: Seq<(D::Addr, nat)>,
    /// the paper's `proposer(h, round)`
    pub proposer: spec_fn(int) -> D::Addr,
}

/// L1-L9.
pub open spec fn init_node<D: Dom>() -> Node<D> {
    Node { round: 0, step: Step::Unstarted, locked: None, valid: None, decision: None, asked: false,
        timers: ISet::empty(), votes: ISet::empty(), props: ISet::empty() }
}

// ---------------------------------------------------------------
// What a set of votes shows
// ---------------------------------------------------------------

pub open spec fn mkvote<D: Dom>(kind: Kind, h: D::Height, r: int, id: Option<D::Id>, from: D::Addr) -> Vote<D> {
    Vote { kind, height: h, round: r, id, from }
}

/// The validators whose vote `(kind, r, id)` is in `votes`.
pub open spec fn voters<D: Dom>(votes: ISet<Vote<D>>, kind: Kind, h: D::Height, r: int, id: Option<D::Id>) -> spec_fn(D::Addr) -> bool {
    |a: D::Addr| votes.contains(mkvote::<D>(kind, h, r, id, a))
}

/// The validators with some vote of this kind at round `r` in `votes`.
pub open spec fn any_voters<D: Dom>(votes: ISet<Vote<D>>, kind: Kind, h: D::Height, r: int) -> spec_fn(D::Addr) -> bool {
    |a: D::Addr| exists|id: Option<D::Id>| votes.contains(#[trigger] mkvote::<D>(kind, h, r, id, a))
}

/// The validators with some vote at round `r` in `votes`.
pub open spec fn round_voters<D: Dom>(votes: ISet<Vote<D>>, h: D::Height, r: int) -> spec_fn(D::Addr) -> bool {
    |a: D::Addr| exists|kind: Kind, id: Option<D::Id>| votes.contains(#[trigger] mkvote::<D>(kind, h, r, id, a))
}

/// `2f + 1` votes `(kind, r, id)`.
pub open spec fn has_quorum<D: Dom>(vals: Seq<(D::Addr, nat)>, votes: ISet<Vote<D>>, kind: Kind, h: D::Height, r: int, id: Option<D::Id>) -> bool {
    quorum(vals, voters::<D>(votes, kind, h, r, id))
}

/// `2f + 1` votes of this kind at round `r`, for anything.
pub open spec fn has_any<D: Dom>(vals: Seq<(D::Addr, nat)>, votes: ISet<Vote<D>>, kind: Kind, h: D::Height, r: int) -> bool {
    quorum(vals, any_voters::<D>(votes, kind, h, r))
}

/// `f + 1` validators voted at round `r`.
pub open spec fn has_skip<D: Dom>(vals: Seq<(D::Addr, nat)>, votes: ISet<Vote<D>>, h: D::Height, r: int) -> bool {
    one_correct(vals, round_voters::<D>(votes, h, r))
}

// ---------------------------------------------------------------
// The rules
// ---------------------------------------------------------------

/// What a process does. `Prop` arguments are the proposal the rule is about, `bool` the application's verdict on it.
pub enum Label<D: Dom> {
    ReceiveVote(Vote<D>),
    ReceiveProp(Prop<D>, bool),
    /// L11-L21 `StartRound(round_p)`
    StartRound,
    /// L18-L19, with the host's answer to `getValue()`
    ProposeValue(D::Value),
    /// L22-L27
    PrevoteFresh(Prop<D>, bool),
    /// L28-L33
    PrevoteAgain(Prop<D>, bool),
    /// L57-L60
    TimeoutPropose,
    /// L34-L35
    AnyPrevotes,
    /// L36-L43
    PolkaForValue(Prop<D>),
    /// L44-L46
    PolkaForNil,
    /// L61-L64
    TimeoutPrevote,
    /// L47-L48
    AnyPrecommits,
    /// L49-L54
    Decide(Prop<D>),
    /// Not in the paper (`source: code`): L49-L54 with a value from a peer that already decided, without the proposer's message or a verdict
    DecideFromPeer(Prop<D>),
    /// L65-L67
    TimeoutPrecommit,
    /// L55-L56
    SkipTo(int),
}

/// The vote a process sends.
pub open spec fn cast<D: Dom>(c: Me<D>, s: Node<D>, kind: Kind, id: Option<D::Id>) -> Seq<Out<D>> {
    seq![Out::Net(Msg::Vote(mkvote::<D>(kind, c.height, s.round, id, c.addr)))]
}

/// The proposal a process sends.
pub open spec fn my_prop<D: Dom>(c: Me<D>, s: Node<D>, v: D::Value, pol: int) -> Seq<Out<D>> {
    seq![Out::Net(Msg::Prop(Prop { height: c.height, round: s.round, value: v, pol, from: c.addr }))]
}

/// The proposal `p` of the process's round is received, from that round's proposer.
pub open spec fn has_prop<D: Dom>(c: Me<D>, s: Node<D>, p: Prop<D>, ok: bool) -> bool {
    &&& s.props.contains((p, ok))
    &&& p.height == c.height
    &&& p.from == (c.proposer)(p.round)
}

/// The prevote of L22-L27: for the value if it is valid and the process is not locked on another.
pub open spec fn fresh_vote<D: Dom>(s: Node<D>, p: Prop<D>, ok: bool) -> Option<D::Id> {
    if ok && (match s.locked { None => true, Some(l) => D::id(l.value) == D::id(p.value) }) { Some(D::id(p.value)) } else { None }
}

/// The prevote of L28-L33: for the value if it is valid and the lock is not newer than the proposal's polka.
pub open spec fn again_vote<D: Dom>(s: Node<D>, p: Prop<D>, ok: bool) -> Option<D::Id> {
    if ok && (match s.locked { None => true, Some(l) => l.round <= p.pol || D::id(l.value) == D::id(p.value) }) { Some(D::id(p.value)) } else { None }
}

/// Moving to round `r`: `StartRound(r)`, up to where the host is told.
pub open spec fn moved<D: Dom>(s: Node<D>, r: int) -> Node<D> {
    Node { round: r, step: Step::Unstarted, asked: false, timers: ISet::empty(), ..s }
}

/// `s_` and `out` are what the rule `l` makes of `s`.
pub open spec fn rule<D: Dom>(c: Me<D>, s: Node<D>, l: Label<D>, s_: Node<D>, out: Seq<Out<D>>) -> bool {
    match l {
        Label::ReceiveVote(v) => {
            &&& s_ == (Node { votes: s.votes.insert(v), ..s })
            &&& out == Seq::<Out<D>>::empty()
        },
        Label::ReceiveProp(p, ok) => {
            &&& s_ == (Node { props: s.props.insert((p, ok)), ..s })
            &&& out == Seq::<Out<D>>::empty()
        },
        Label::StartRound => {
            &&& s.step == Step::Unstarted
            &&& if (c.proposer)(s.round) == c.addr {
                match s.valid {
                    // L15-L16, L19
                    Some(v) => {
                        &&& s_ == (Node { step: Step::Propose, timers: ISet::empty(), asked: false, ..s })
                        &&& out == my_prop::<D>(c, s, v.value, v.round)
                    },
                    // L18: ask the host, which has until the propose timer ends
                    None => {
                        &&& s_ == (Node { step: Step::Propose, timers: iset![Clock::Propose], asked: true, ..s })
                        &&& out == seq![Out::<D>::Schedule(Clock::Propose, s.round), Out::<D>::GetValue(s.round)]
                    },
                }
            } else {
                // L21
                &&& s_ == (Node { step: Step::Propose, timers: iset![Clock::Propose], asked: false, ..s })
                &&& out == seq![Out::<D>::Schedule(Clock::Propose, s.round)]
            }
        },
        Label::ProposeValue(v) => {
            &&& s.step == Step::Propose && s.asked
            &&& s_ == (Node { asked: false, ..s })
            &&& out == my_prop::<D>(c, s, v, -1)
        },
        Label::PrevoteFresh(p, ok) => {
            &&& s.step == Step::Propose
            &&& has_prop::<D>(c, s, p, ok) && p.round == s.round && p.pol == -1
            &&& s_ == (Node { step: Step::Prevote, ..s })
            &&& out == cast::<D>(c, s, Kind::Prevote, fresh_vote::<D>(s, p, ok))
        },
        Label::PrevoteAgain(p, ok) => {
            &&& s.step == Step::Propose
            &&& has_prop::<D>(c, s, p, ok) && p.round == s.round && 0 <= p.pol < s.round
            &&& has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, p.pol, Some(D::id(p.value)))
            &&& s_ == (Node { step: Step::Prevote, ..s })
            &&& out == cast::<D>(c, s, Kind::Prevote, again_vote::<D>(s, p, ok))
        },
        Label::TimeoutPropose => {
            &&& s.step == Step::Propose
            &&& s_ == (Node { step: Step::Prevote, ..s })
            &&& out == cast::<D>(c, s, Kind::Prevote, None)
        },
        Label::AnyPrevotes => {
            &&& s.step == Step::Prevote && !s.timers.contains(Clock::Prevote)
            &&& has_any::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round)
            &&& s_ == (Node { timers: s.timers.insert(Clock::Prevote), ..s })
            &&& out == seq![Out::<D>::Schedule(Clock::Prevote, s.round)]
        },
        Label::PolkaForValue(p) => {
            &&& s.step == Step::Prevote || s.step == Step::Precommit
            &&& has_prop::<D>(c, s, p, true) && p.round == s.round
            &&& has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round, Some(D::id(p.value)))
            &&& if s.step == Step::Prevote {
                // L38-L41
                &&& s_ == (Node { step: Step::Precommit, locked: Some(At { value: p.value, round: s.round }), valid: Some(At { value: p.value, round: s.round }), ..s })
                &&& out == cast::<D>(c, s, Kind::Precommit, Some(D::id(p.value)))
            } else {
                // L42-L43
                &&& s_ == (Node { valid: Some(At { value: p.value, round: s.round }), ..s })
                &&& out == Seq::<Out<D>>::empty()
            }
        },
        Label::PolkaForNil => {
            &&& s.step == Step::Prevote
            &&& has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round, None)
            &&& s_ == (Node { step: Step::Precommit, ..s })
            &&& out == cast::<D>(c, s, Kind::Precommit, None)
        },
        Label::TimeoutPrevote => {
            &&& s.step == Step::Prevote
            &&& s_ == (Node { step: Step::Precommit, ..s })
            &&& out == cast::<D>(c, s, Kind::Precommit, None)
        },
        Label::AnyPrecommits => {
            &&& s.step != Step::Commit && !s.timers.contains(Clock::Precommit)
            &&& has_any::<D>(c.vals, s.votes, Kind::Precommit, c.height, s.round)
            &&& s_ == (Node { timers: s.timers.insert(Clock::Precommit), ..s })
            &&& out == seq![Out::<D>::Schedule(Clock::Precommit, s.round)]
        },
        Label::Decide(p) => {
            &&& has_prop::<D>(c, s, p, true)
            &&& decides::<D>(c, s, p, s_, out)
        },
        Label::DecideFromPeer(p) => decides::<D>(c, s, p, s_, out),
        Label::TimeoutPrecommit => {
            &&& s.step != Step::Commit
            &&& s_ == moved::<D>(s, s.round + 1)
            &&& out == seq![Out::<D>::NewRound(s.round + 1)]
        },
        Label::SkipTo(r) => {
            &&& s.step != Step::Commit && s.round < r
            &&& has_skip::<D>(c.vals, s.votes, c.height, r)
            &&& s_ == moved::<D>(s, r)
            &&& out == seq![Out::<D>::NewRound(r)]
        },
    }
}

/// L49-L51: nothing is decided yet, and `2f + 1` precommits at the proposal's round are for its value.
pub open spec fn decides<D: Dom>(c: Me<D>, s: Node<D>, p: Prop<D>, s_: Node<D>, out: Seq<Out<D>>) -> bool {
    &&& s.decision is None && s.step != Step::Commit
    &&& p.height == c.height
    &&& has_quorum::<D>(c.vals, s.votes, Kind::Precommit, c.height, p.round, Some(D::id(p.value)))
    &&& s_ == (Node { step: Step::Commit, decision: Some(At { value: p.value, round: p.round }), ..s })
    &&& out == seq![Out::Decide(s.round, p)]
}

} // verus!
