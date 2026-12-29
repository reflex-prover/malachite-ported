"""The wrong versions of the case that Verus must reject, and the other right ones it must accept.

A case is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once. `how`:
  None     verify the module of the edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only
  "ok"     the change must verify
  "gate"   the whole case verifies, and stated.py, which check.sh runs after Verus, must refuse it
What Verus must report for each is in expected.json. The wrong ports of a review are in wrong_ports.py."""

from wrong_ports import WRONG_PORTS

P = "ports/malachite/"
D = P + "driver/driver.rs"
MUX = P + "driver/mux.rs"
MO = P + "driver/model.rs"
PK = P + "driver/proposal_keeper.rs"
SM = P + "state_machine/state_machine.rs"
ST = P + "state_machine/state.rs"
VK = P + "votekeeper/keeper.rs"
EV = P + "votekeeper/evidence.rs"
VW = P + "votekeeper/value_weights.rs"
RW = P + "votekeeper/round_weights.rs"
CT = P + "votekeeper/count.rs"
TY = P + "types.rs"
MA = P + "machine.rs"
EX = P + "exec_bridge.rs"
CL = P + "driver/claims.rs"
FE = P + "driver/feed.rs"
SH = P + "shown.rs"
ME = P + "memory.rs"
RV = P + "votekeeper/round_votes.rs"
SE = P + "driver/settled.rs"
CO = P + "contracts.rs"
T = "protocol/Tendermint/"

# F1: how v0.6.0-rc.3 begins `apply_input`. The round state is taken out, and an error leaves without it.
ASK_PROPOSER = """        let proposer_address = match self.get_proposer() {
            Ok(proposer) => proposer.address().clone(),
"""
WITH_STATE = "        let (previous_step, output) = self.with_round_state("
TAKE = "        let lost_state = replace(&mut self.round_state, RoundState::default());\n"
PUT_BACK = "        self.round_state = lost_state;\n"
RETURN_ERROR = """                assert(d0.handed() + Seq::<t::Out<Sh<Ctx>>>::empty() =~= d0.handed());
                return Err(e);
            },
        };

        let (previous_step"""
CLOSURE = """        let (previous_step, output) = self.with_round_state(|ctx: &Ctx, address: &Ctx::Address, round_state: RoundState<Ctx>| -> (r: (RoundState<Ctx>, (Step, Option<RoundOutput<Ctx>>)))
            requires applies::<Ctx>(round_state, input_round, input),
            ensures ({
                let nx = next_of::<Ctx>(round_state, *address, proposer_address, input_round, input);
                &&& r.0 == (RoundState::<Ctx> { scheduled_timeouts: r.0.scheduled_timeouts, ..nx.s })
                &&& timers_v(r.0.scheduled_timeouts) == nx.timers
                &&& r.1.0 == round_state.step && r.1.1 == nx.out
            })
        {
            let previous_step = round_state.step;
            let info = Info::new(input_round, address, &proposer_address);
            let transition = round_state.apply(ctx, &info, input);
            (transition.next_state, (previous_step, transition.output))
        });
"""
CLONED = """        let previous_step = self.round_state.step;
        let info = Info::new(input_round, &self.address, &proposer_address);
        let transition = self.round_state.clone().apply(&self.ctx, &info, input);
        let output = transition.output;
        self.round_state = transition.next_state;
"""

# F2: what the port adds to upstream's `check_equivocation`, and its contract.
SAME_PROPOSAL = """            // [fix F2] the round's first proposal again, with another verdict: not a second proposal
            if existing.message.eq(&proposal.message) { return StoreProposalResult::Stored; }

"""
SAME_ENSURES = "ensures r == (if self.proposals@.len() > 1 && self.proposals@[0].0.message != proposal.message { StoreProposalResult"
UPSTREAM_ENSURES = "ensures r == (if self.proposals@.len() > 1 { StoreProposalResult"

AGREED = """            lemma_no_other_polka::<D>(y, ds, e.round, D::id(e.value), d.round, D::id(d.value));
        }
    }
}"""

def entry_controls():
    """Run one mutation per audited method, after constructing its result.
    Fail closed if the public method list or the tail layout changes.
    """
    from pathlib import Path
    import re
    case = Path(__file__).resolve().parents[2]
    table = (case / "docs/ghost-log/malachite/audit-surface.md").read_text().split("## Host contracts")[0]
    for file, owner in ((D, "Driver"), (MA, "Machine")):
        source = (case / "src" / file).read_text()
        names = re.findall(r"^    pub fn (\w+)\(", source, re.M)
        listed = re.findall(r"^\| `(\w+)` \| `src/" + re.escape(file) + r":", table, re.M)
        if not names or sorted(names) != sorted(listed):
            raise ValueError(f"{owner} methods differ from the audit surface")
        for name in names:
            start = source.index("    pub fn " + name + "(")
            body = source.index("\n    {", start) + 6
            end = source.index("}", body) if source[body] == " " else source.index("\n    }", body)
            head, code = source[start:body], source[body:end].strip()
            if name == "move_to_height":
                prefix, tail = code, ""
            elif name == "get_proposer":
                prefix, tail = code.split("\n", 1)
            elif code.startswith("match "):
                prefix, tail = "", code
            else:
                prefix, _, tail = code.rpartition("\n")
                tail = tail.strip()
            if tail:
                prefix += "\n        let completed = " + tail + ";"
            edit = head + "\n        " + prefix.strip() + "\n        assert(false);\n"
            if tail:
                edit += "        completed\n"
            yield (f"{owner}::{name}: false at the end", [(file, source[start:end], edit + "    ")], None)

    # The other reachable exits. A pending-input error already proves false.
    for name, statement in (("process without output", "return Ok(none);"),
                            ("process error", "return Err(e);"),
                            ("valid proposal found", "return Some(proposal);")):
        source_driver = (case / "src" / D).read_text()
        start = source_driver.index("    pub fn " + ("process(" if name.startswith("process") else "valid_proposal_for_round_and_value("))
        pos = source_driver.index(statement, start)
        old = source_driver[start:pos + len(statement)]
        yield (f"Driver: false at early return ({name})", [(D, old, old[:-len(statement)] + "assert(false);\n                " + statement)], None)


CASES = [
    # ---- what crosses is what the log records (guide section 11) ----
    ("an input is given with no record", [(MA, "        proof { self.given.borrow_mut().cross(seq![m]); }\n", "")], None),
    ("outputs are handed out with no record", [(MA, "        proof { self.gave.borrow_mut().cross(outputs_of::<Ctx>(k)); }\n", "")], None),
    ("outputs are recorded that nobody got", [(MA, "cross(outputs_of::<Ctx>(k)); }", "cross(outputs_of::<Ctx>(k) + outputs_of::<Ctx>(k)); }")], None),
    ("a call is left out of the run", [(MA, """        let ghost k = Call::<Ctx>::Process(m, r);
        proof { self.gave.borrow_mut().cross(outputs_of::<Ctx>(k)); }
        self.run = Ghost(self.run@.then(k, self.driver));
""", """        let ghost k = Call::<Ctx>::Process(m, r);
        proof { self.gave.borrow_mut().cross(outputs_of::<Ctx>(k)); }
""")], None),
    ("a vote is stored and its arrival is not logged", [(D, "            hear::<Ctx>(self.log.borrow_mut(), d0, seq![vote]);\n", "")], None),
    ("a proposal is stored and its arrival is not logged", [(D, "        proof { hear_proposal::<Ctx>(self.log.borrow_mut(), d0, proposal, validity); }\n", "")], None),
    ("a certificate's votes are stored and their arrival is not logged", [(D, """            hear::<Ctx>(self.log.borrow_mut(), d0, certificate.spec_votes());
        }
        let ghost dh = *self;

        // A commit certificate""", """        }
        let ghost dh = *self;

        // A commit certificate""")], None),
    ("the state changes and no rule is logged", [(D, "                note::<Ctx>(self.log.borrow_mut(), d0, d1, d, peer);\n", "")], None),
    ("another rule is logged than the one followed", [(D, "note::<Ctx>(self.log.borrow_mut(), d0, d1, d, peer);", "note::<Ctx>(self.log.borrow_mut(), d0, d1, (d.0, RoundInput::<Ctx>::PolkaNil), peer);")], None),
    ("a decision from a peer is logged as the driver's own", [(D, "self.apply_input(round, RoundInput::ProposalAndPrecommitValue(proposal), Ghost(true));", "self.apply_input(round, RoundInput::ProposalAndPrecommitValue(proposal), Ghost(false));")], None),

    # ---- the theorem says something, and needs what it asks for ----
    ("top theorem: false at the end", [(EX, "    lemma_values::<Ctx>(ms);\n", "    lemma_values::<Ctx>(ms);\n    assert(false);\n")], None),
    ("top theorem: a third of the power may be faulty", [(T + "dist.rs", "    &&& 3 * power(y.vals, faulty::<D>(y)) < total(y.vals)\n", "    &&& 3 * power(y.vals, faulty::<D>(y)) <= total(y.vals)\n")], "whole"),
    ("top theorem: two machines may share an address", [(T + "dist.rs", "    &&& forall|i: int, j: int| 0 <= i < j < y.procs.len() ==> y.procs[i] != y.procs[j]\n", "")], "whole"),
    ("top theorem: the machines may be at other heights", [(EX, "{ m.ok() && m.driver.me() == me_of::<Sh<Ctx>>(y, i) }", "{ m.ok() && m.driver.me().addr == y.procs[i] }")], None),
    ("top theorem: a machine's driver need not come from its calls", [(MA, "        &&& self.run@.at.last() == self.driver\n", "")], "in exec_bridge"),
    ("top theorem: a machine need not begin at the beginning", [(MA, "        &&& exists|h: Ctx::Height, vs: Ctx::ValidatorSet, a: Ctx::Address, p: spec_fn(int) -> Ctx::Address| #[trigger] begun::<Ctx>(self.at[0], h, vs, a, p)\n", "")], "in exec_bridge"),
    ("top theorem: a machine's record of its outputs may say anything", [(MA, "        &&& self.gave@@ == outputs::<Ctx>(self.run@.calls)\n", "")], "in exec_bridge"),
    ("top theorem: the calls of one machine may overlap", [(EX, "    &&& forall|i: int, x: int, z: int| 0 <= i < ms.len() && 0 <= x && z == x + 1 && z < ts[i].len() ==> #[trigger] te[i][x] <= #[trigger] ts[i][z]\n", "")], None),
    ("top theorem: a message may arrive that nobody sent", [(EX, "        faulty::<Sh<Ctx>>(y)((#[trigger] took_at::<Ctx>(ms[i], x)[q]).from()) || sent_before::<Ctx>(ms, te, took_at::<Ctx>(ms[i], x)[q], ts[i][x])\n",
        "        faulty::<Sh<Ctx>>(y)((#[trigger] took_at::<Ctx>(ms[i], x)[q]).from()) || !faulty::<Sh<Ctx>>(y)(took_at::<Ctx>(ms[i], x)[q].from())\n")], None),
    ("top theorem: a message may arrive before it is sent", [(EX, "gives::<Ctx>(ms[j].run@.calls[c], p) && te[j][c] < now\n", "gives::<Ctx>(ms[j].run@.calls[c], p)\n")], None),
    ("top theorem: without theorem_exec_run", [(EX, "gx::theorem_exec_run::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, runs);", "Seq::empty();")], None),
    ("top theorem: without theorem_safety", [(EX, " by { theorem_safety::<D>(y, b, k); }\n", " by { }\n")], None),
    ("top theorem: without lemma_end", [(EX, "    lemma_end::<D>(y, logs, sched);\n", "")], None),
    *entry_controls(),
    ("specification: false at the end of theorem_agreement", [(T + "safety.rs", AGREED, AGREED[:-1] + "    assert(false);\n}")], "whole"),
    ("specification: false at the end of theorem_safety", [(T + "safety.rs", "    if k + 1 < b.len() { lemma_next_inv::<D>(y, b[k], b[k + 1]); }\n", "    if k + 1 < b.len() { lemma_next_inv::<D>(y, b[k], b[k + 1]); }\n    assert(false);\n")], "whole"),

    # ---- F1: upstream's code before its fix, and another fix ----
    ("F1: a proposer who is no validator loses the round state", [(D, ASK_PROPOSER, TAKE + ASK_PROPOSER), (D, WITH_STATE, PUT_BACK + WITH_STATE)], None),
    ("F1: an error puts back the lock and the valid value, and nothing else", [
        (D, ASK_PROPOSER, "        let lost_state = replace(&mut self.round_state, RoundState::default());\n" + ASK_PROPOSER),
        (D, RETURN_ERROR, """                assert(d0.handed() + Seq::<t::Out<Sh<Ctx>>>::empty() =~= d0.handed());
                self.round_state.locked = lost_state.locked;
                self.round_state.valid = lost_state.valid;
                return Err(e);
            },
        };
        self.round_state = lost_state;

        let (previous_step""")], None),
    ("F1 fixed another way: the state machine is given a copy", [(D, CLOSURE, CLONED)], "ok"),

    # ---- clause 1: Algorithm 1 ----
    ("L11: a proposer with a valid value asks for another", [(SM, "    match &state.valid {\n        Some(round_value) => {", "    match &state.locked {\n        Some(round_value) => {")], None),
    ("L16: the valid value is proposed without its round", [(SM, "round_value.value.clone(), pol_round, address.clone());", "round_value.value.clone(), Round::Nil, address.clone());")], None),
    ("L20: no propose timer", [(SM, """        (Step::Unstarted, Input::NewRound(round)) => {
            state.update_round(round);

            // We are not the proposer
            schedule_timeout_propose(state)
""", """        (Step::Unstarted, Input::NewRound(round)) => {
            state.update_round(round);

            // We are not the proposer
            Transition::to(state.with_step(Step::Propose))
""")], None),
    ("L20: the timers of the last round are kept", [(ST, "        self.round = round;\n        self.scheduled_timeouts.clear();\n", "        self.round = round;\n")], None),
    ("L22: a fresh proposal is prevoted whatever the lock", [(SM, """        Some(_) => {
            // locked on a different value
            NilOrVal::Nil
        }
""", """        Some(_) => {
            // locked on a different value
            NilOrVal::Val(proposed)
        }
""")], None),
    ("L22: a proposal that names a polka is prevoted without it", [(SM, "            if this_round && proposal.pol_round().is_nil() =>\n", "            if this_round =>\n")], None),
    ("L22: a value not locked is prevoted nil", [(SM, """        None => {
            // not locked, prevote the value
            NilOrVal::Val(proposed)
        }
    };

    let output = Output::prevote(""", """        None => {
            // not locked, prevote the value
            NilOrVal::Nil
        }
    };

    let output = Output::prevote(""")], None),
    ("L26: an invalid value is prevoted", [(MUX, "        if !validity.is_valid() {\n            if self", "        if false && !validity.is_valid() {\n            if self")], None),
    ("L28: a polka of the proposal's own round will do", [(MUX, "            && proposal.pol_round().lt(&self.round_state.round)\n", "            && proposal.pol_round().le(&self.round_state.round)\n")], None),
    ("L28: the lock gives way to an earlier polka", [(SM, "        Some(locked) if locked.round.le(&vr) => {\n", "        Some(locked) if vr.le(&locked.round) => {\n")], None),
    ("L28: the lock does not give way to a later polka", [(SM, "        Some(locked) if locked.round.le(&vr) => {\n", "        Some(locked) if false && locked.round.le(&vr) => {\n")], None),
    ("L34: the prevote timer starts once more", [(SM, """        let output = Output::schedule_timeout(state.round, TimeoutKind::Prevote);
        Transition::to(state).with_output(output)
    } else {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Prevote));
        Transition::to(state)
""", """        let output = Output::schedule_timeout(state.round, TimeoutKind::Prevote);
        Transition::to(state).with_output(output)
    } else {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Prevote));
        let output = Output::schedule_timeout(state.round, TimeoutKind::Prevote);
        Transition::to(state).with_output(output)
""")], None),
    ("L36: a value is precommitted and not locked", [(SM, "        .set_locked(value.clone())\n", "")], None),
    ("L36: a value is precommitted and not valid", [(SM, "        .set_locked(value.clone())\n        .set_valid(value.clone())\n", "        .set_locked(value.clone())\n")], None),
    ("L36: the lock is of the round before", [(ST, "{ Self { locked: Some(RoundValue::new(value, self.round)), ..self } }", "{ Self { locked: Some(RoundValue::new(value, Round::Some(0))), ..self } }")], None),
    ("L36: a value is precommitted from the propose step", [(SM, "        (Step::Prevote, Input::ProposalAndPolkaCurrent(proposal)) if this_round => {", "        (Step::Propose, Input::ProposalAndPolkaCurrent(proposal)) if this_round => {")], None),
    ("L37: a polka of any round will do", [(SM, "        (Step::Prevote, Input::ProposalAndPolkaCurrent(proposal)) if this_round => {", "        (Step::Prevote, Input::ProposalAndPolkaCurrent(proposal)) => {")], None),
    ("L42: a late polka changes the lock", [(SM, "{ Transition::to(state.set_valid(proposal.value().clone())) }", "{ Transition::to(state.set_valid(proposal.value().clone()).set_locked(proposal.value().clone())) }")], None),
    ("L42: a late polka is not noticed", [(SM, "{ Transition::to(state.set_valid(proposal.value().clone())) }", "{ Transition::to(state) }")], None),
    ("L45: a polka for nil unlocks", [(SM, "    let output = Output::Vote(new_precommit(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));\n\n    Transition::to(state.with_step", "    let output = Output::Vote(new_precommit(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));\n    let state = State { locked: None, ..state };\n\n    Transition::to(state.with_step")], None),
    ("L47: no precommit timer", [(SM, "        (_, Input::PrecommitAny) if this_round => {\n            schedule_timeout_precommit(state)\n", "        (_, Input::PrecommitAny) if this_round => {\n            Transition::to(state)\n")], None),
    ("L49: a second decision replaces the first", [(SM, "        // We decided a different value\n        Some(_) => Transition::invalid(state),\n        // First time we see a decision\n        None => {", "        // First time we see a decision\n        _ => {")], None),
    ("L49: decided, and still in its step", [(SM, "                .set_decision(proposal.round(), proposal.value().clone())\n                .with_step(Step::Commit);", "                .set_decision(proposal.round(), proposal.value().clone());")], None),
    ("L49: the decision names the wrong round", [(SM, "                .set_decision(proposal.round(), proposal.value().clone())", "                .set_decision(round, proposal.value().clone())")], None),
    ("L49: a decision is not told", [(SM, "            let output = Output::decision(round, proposal.clone());\n            Transition::to(new_state).with_output(output)", "            let output = Output::<Ctx>::decision(round, proposal.clone());\n            Transition::to(new_state)")], None),
    ("L55: a skip goes back", [(SM, "        (_, Input::SkipRound(round)) if state.round.lt(&round) => {", "        (_, Input::SkipRound(round)) => {")], None),
    ("L55: a skip forgets the lock", [(SM, "    let new_state = state.with_round(round).with_step(Step::Unstarted);", "    let new_state = State { locked: None, ..state.with_round(round).with_step(Step::Unstarted) };")], None),
    ("L55: a skip keeps the step", [(SM, "    let new_state = state.with_round(round).with_step(Step::Unstarted);", "    let new_state = state.with_round(round);")], None),
    ("L57: the propose timer of another round counts", [(SM, "        (Step::Propose, Input::TimeoutPropose) if this_round => {", "        (Step::Propose, Input::TimeoutPropose) => {")], None),
    ("L61: the prevote timer prevotes once more", [(SM, "        (Step::Prevote, Input::TimeoutPrevote) if this_round => {\n            precommit_nil(", "        (Step::Prevote, Input::TimeoutPrevote) if this_round => {\n            prevote_nil(")], None),
    ("L65: the precommit timer skips a round", [(SM, "            round_skip(state, info.input_round.increment())", "            round_skip(state, info.input_round.increment().increment())")], None),
    ("L65: the precommit timer does nothing", [(SM, "            round_skip(state, info.input_round.increment())", "            Transition::invalid(state)")], None),
    ("after the decision the timers go on", [(SM, "        (Step::Commit, _) => Transition::invalid(state),\n", "        (Step::Commit, Input::TimeoutPrecommit) if this_round => round_skip(state, info.input_round.increment()),\n        (Step::Commit, _) => Transition::invalid(state),\n")], None),

    # ---- clause 3: thresholds ----
    ("a quorum is two thirds, not more", [(TY, "        lhs > rhs\n", "        lhs >= rhs\n")], None),
    ("the cross-product is taken in 64 bits", [(TY, "        let lhs = weight as u128 * self.denominator as u128;\n", "        let lhs = weight.wrapping_mul(self.denominator) as u128;\n")], None),
    ("the fraction is rounded down", [(TY, "        lhs > rhs\n", "        weight > ((rhs / self.denominator as u128) as u64)\n")], None),
    ("specification: two thirds are a quorum", [(T + "types.rs", "    3 * power(vals, p) > 2 * total(vals)\n", "    3 * power(vals, p) >= 2 * total(vals)\n")], "whole"),
    ("specification: half is a quorum", [(T + "types.rs", "    3 * power(vals, p) > 2 * total(vals)\n", "    2 * power(vals, p) > total(vals)\n")], "whole"),
    ("specification: one vote is enough to skip", [(T + "types.rs", "    3 * power(vals, p) > total(vals)\n", "    power(vals, p) > 0\n")], "whole"),
    ("the sum of the weights is taken in 32 bits", [(VW, "            weight = weight.checked_add(e[i].1).unwrap();\n", "            weight = weight.checked_add((e[i].1 as u32) as u64).unwrap();\n")], None),
    ("a value's weight is replaced, not added to", [(VW, "        let entry = old_weight.checked_add(weight).unwrap();\n", "        let entry = weight;\n")], None),
    ("a superseded vote keeps its weight", [(VW, "        let remaining = entry.checked_sub(weight).unwrap();\n", "        let remaining = entry;\n")], None),
    ("a validator's weight in a round is written again", [(RW, "        if self.map.get(address).is_none() {\n            self.map.insert(address.clone(), weight);\n        }\n", "        self.map.insert(address.clone(), weight);\n")], None),
    ("a threshold for any vote asks for nil votes", [(CT, "                let sum_weight = self.values_weights.sum();\n", "                let sum_weight = self.values_weights.get(&NilOrVal::Nil);\n")], None),

    # ---- the vote keeper ----
    ("a validator's second vote is counted", [(VK, "                self.evidence.add(existing, conflicting);\n\n", "                self.evidence.add(existing, conflicting);\n                per_round.addresses_weights.set_once(vote.message.validator_address(), weight);\n                per_round.received_votes.push(vote.clone());\n\n")], None),
    ("a stranger's vote is counted", [(VK, """                self.per_round.insert(vote_round, per_round);
                proof { lemma_rounds_kept::<Ctx>(*old(self), *self, q); }
                return None;
            },
            Some(validator) => validator.voting_power(),""", """                1
            },
            Some(validator) => validator.voting_power(),""")], None),
    ("a round's votes are lost when a stranger votes", [(VK, """                self.per_round.insert(vote_round, per_round);
                proof { lemma_rounds_kept::<Ctx>(*old(self), *self, q); }
                return None;
            },
            Some(validator) => validator.voting_power(),""", """                return None;
            },
            Some(validator) => validator.voting_power(),""")], None),
    ("an equivocation leaves no evidence", [(VK, "                self.evidence.add(existing, conflicting);\n\n", "")], None),
    ("a certified vote does not take the place of the stored one", [(VK, "                    self.received_votes.set(idx, vote);\n                    assert(self.received_votes@ =~= kv2);\n                    return Err", "                    return Err")], None),
    ("a vote's extension is not taken over", [(VK, "                self.received_votes.set(idx, vote);\n                assert(self.received_votes@ =~= kv2);\n            }\n            return Ok(());", "            }\n            return Ok(());")], None),
    ("an accepted vote is not stored", [(VK, "        self.received_votes.push(vote);\n", "")], None),
    ("a precommit is taken for a prevote", [(VK, "            if v.message.vote_type() == vote_type && v.message.validator_address().eq(address) {", "            if v.message.validator_address().eq(address) {")], None),
    ("a skip wins over a decision", [(VK, "            (VoteType::Precommit, Threshold::Value(v)) => Some(Output::PrecommitValue(v)),\n\n            (_, _) => Some(Output::SkipRound(future_round)),", "            (_, _) => Some(Output::SkipRound(future_round)),")], None),
    ("precommits for nil are not a quorum of any", [(VK, "            (VoteType::Precommit, Threshold::Nil) => Some(Output::PrecommitAny),", "            (VoteType::Precommit, Threshold::Nil) => None,")], None),
    ("a threshold is told more than once", [(VK, "                per_round.emitted_outputs.insert(output.clone());\n", "")], None),
    ("a skip needs two thirds", [(VK, "            && self.threshold_params.honest.is_met(", "            && self.threshold_params.quorum.is_met(")], None),
    ("votes of the driver's own round make it skip", [(VK, "        let skip_round = if round.lt(&vote.message.round())\n", "        let skip_round = if round.le(&vote.message.round())\n")], None),
    ("a polka leaves no certificate", [(VK, "                per_round.polka_certificate = Some(PolkaCertificate::new(", "                let dropped = Some(PolkaCertificate::<Ctx>::new(")], None),
    ("a polka certificate holds every prevote", [(VK, "VoteType::Prevote, &value);\n                proof {", "VoteType::Prevote, &NilOrVal::Nil);\n                proof {")], None),
    ("a commit certificate is found for another value", [(VK, "        match self.commit_certificate_for_round(round) {\n            Some(cert) => if cert.value_id.eq(value_id) { Some(cert) } else { None },", "        match self.commit_certificate_for_round(round) {\n            Some(cert) => Some(cert),")], None),
    ("evidence is kept without end", [(EV, "                if !already_exists && evidence.len() < MAX_EVIDENCE_PER_VALIDATOR {", "                if !already_exists {")], None),
    ("evidence is kept twice", [(EV, "                if !already_exists && evidence.len() < MAX_EVIDENCE_PER_VALIDATOR {", "                if evidence.len() < MAX_EVIDENCE_PER_VALIDATOR {")], None),
    ("the evidence handed over is kept too", [(VK, "    { replace(&mut self.evidence, EvidenceMap::new()) }", "    { let r = replace(&mut self.evidence, EvidenceMap::new()); let none = EvidenceMap::<Ctx>::new(); self.evidence = r; none }")], None),

    # ---- the proposal keeper and the multiplexer ----
    ("a verdict turns from valid to invalid", [(PK, "            (Validity::Valid, Validity::Invalid) => current,", "            (Validity::Valid, Validity::Invalid) => new,")], None),
    ("a verdict never turns valid", [(PK, "            (Validity::Invalid, Validity::Valid) => new,", "            (Validity::Invalid, Validity::Valid) => current,")], None),
    ("a second proposal is not stored", [(PK, "                self.proposals.push((proposal.clone(), validity));\n", "                if self.proposals.len() == 0 { self.proposals.push((proposal.clone(), validity)); }\n")], None),
    ("two proposals are no equivocation", [(PK, "        if self.proposals.len() > 1 {", "        if self.proposals.len() > 2 {")], None),
    ("evidence of two proposals is dropped", [(MUX, "            self.proposal_keeper.record_evidence(existing, conflicting);\n", "")], None),
    ("a commit certificate decides on an invalid value", [(MUX, "            if validity.is_valid() {\n                return RoundInput::ProposalAndPrecommitValue(signed_proposal.message.clone());\n            }\n", "            return RoundInput::ProposalAndPrecommitValue(signed_proposal.message.clone());\n")], None),
    ("a commit certificate of a later round is not followed", [(MUX, "            RoundInput::SkipRound(certificate_round)\n        } else {\n            RoundInput::PrecommitAny\n", "            RoundInput::PrecommitAny\n        } else {\n            RoundInput::PrecommitAny\n")], None),
    ("a commit certificate is not stored", [(MUX, "        self.vote_keeper.store_commit_certificate(certificate);\n", "")], None),
    ("a certificate's last vote is left out", [(MUX, "        while i < votes.len()\n", "        while i + 1 < votes.len()\n")], None),
    ("a proposal does not find its commit certificate", [(MUX, "            && (self.vote_keeper.commit_certificate(proposal.round(), &proposal.value().id()).is_some()\n                || self", "            && (self")], None),
    ("a decision waits for the proposal's own round", [(MUX, "        if self.round_state.decision.is_none()\n", "        if self.round_state.decision.is_none() && self.round_state.round == proposal.round()\n")], None),
    ("a step change does not look at the proposals", [(MUX, "                    if let Some(input) = self.multiplex_proposal(proposal.clone(), *validity) {\n                        result.push((self.round(), input))\n                    }\n", "")], None),
    ("a step change does not look at the precommits", [(MUX, "    if has_precommit_any(votekeeper, round) {\n        outputs.push(VKOutput::PrecommitAny)\n    }\n", "")], None),
    ("a polka for a value invalid here is one for it", [(MUX, "                        _ if round_match && validity.is_valid() => (", "                        _ if round_match => (")], None),

    # ---- the driver ----
    ("an input of another height is taken", [(D, "        if !self.height().eq(vote.message.height()) {\n", "        if false && !self.height().eq(vote.message.height()) {\n")], None),
    ("the wrong height is named in an error", [(D, "vote_height: vote.message.height().clone(), consensus_height: self.height() });", "vote_height: self.height(), consensus_height: self.height() });")], None),
    ("a round begun forgets the lock", [(D, "            self.round_state.round = round;\n        } else {", "            self.round_state = RoundState::new(height, round);\n        } else {")], None),
    ("the proposer of the round is not kept", [(D, "        self.proposer = Some(proposer);\n", "")], None),
    ("what a new step allows is not done", [(D, "            self.pending_inputs = pending_inputs;\n", "")], None),
    ("only the first waiting input is done", [(D, """                    Ok(Some(output)) => {
                        let ghost o = output;
                        let ghost before = outputs@;
                        self.lift_output(output, &mut outputs);""", """                    Ok(Some(output)) => {
                        let ghost o = output;
                        let ghost before = outputs@;""")], None),
    ("the host is asked for a value and no timer is set", [(D, "                outputs.push(Output::ScheduleTimeout(timeout));\n                outputs.push(Output::GetValue(height, round, timeout));", "                outputs.push(Output::GetValue(height, round, timeout));")], None),
    ("a vote cast is not handed out", [(D, "            self.set_last_vote_cast(&vote);\n            outputs.push(Output::Vote(vote));\n", "            self.set_last_vote_cast(&vote);\n")], None),
    ("a vote cast is not remembered", [(D, "            self.set_last_vote_cast(&vote);\n", "")], None),
    ("a prevote is remembered as a precommit", [(D, "                VoteType::Prevote => self.last_prevote = Some(vote.clone()),", "                VoteType::Prevote => self.last_precommit = Some(vote.clone()),")], None),
    ("a precommit for the valid value is held back", [(D, "                            valid.value.id().eq(value_id)\n", "                            !valid.value.id().eq(value_id)\n")], None),
    ("a round is skipped without a certificate", [(D, "            VKOutput::SkipRound(round) => {\n                self.store_skip_round_certificate(*round);\n            }\n", "")], None),
    ("a certificate for a round takes every vote twice", [(D, "            if seen_addresses.insert(received[i].message.validator_address().clone()) { skip_votes.push(received[i].clone()); }", "            skip_votes.push(received[i].clone());")], None),
    ("a precommit certificate holds prevotes", [(D, "            if received[i].message.vote_type() == VoteType::Precommit { precommits.push(received[i].clone()); }", "            precommits.push(received[i].clone());")], None),
    ("the precommit timer leaves an old certificate", [(D, "                    self.ensure_precommit_round_certificate(timeout.round);\n", "")], None),
    ("a round certificate is lost when a vote arrives", [(D, "        let kept_output = self.vote_keeper.apply_vote(vote, this_round);\n", "        self.round_certificate = None;\n        let kept_output = self.vote_keeper.apply_vote(vote, this_round);\n")], None),
    ("a sync decision needs no certificate", [(D, "            None => { return Err(Error::CertificateNotFound { round, value_id }); },\n        };\n\n        // Sanity", "            None => { return Ok(None); },\n        };\n\n        // Sanity")], None),
    ("another height begins with the old votes", [(D, "        self.vote_keeper = vote_keeper;\n\n", "        let dropped: VoteKeeper<Ctx> = vote_keeper;\n\n")], None),
    ("another height begins with the old lock", [(D, "        self.round_state = round_state;\n        self.round_certificate = None;\n", "        let dropped: RoundState<Ctx> = round_state;\n        self.round_certificate = None;\n")], None),
    ("another height begins with the last votes", [(D, "        self.pending_inputs = Vec::new();\n        self.last_prevote = None;\n", "        self.pending_inputs = Vec::new();\n")], None),
    ("a valid proposal is looked up without its verdict", [(D, "            if validity.is_valid() {\n                return Some(proposal);\n            }\n", "            return Some(proposal);\n")], None),
    ("the step is read as another", [(D, "    { self.round_state.step == Step::Prevote }", "    { self.round_state.step == Step::Precommit }")], None),

    # ---- the specification ----
    ("specification: L23 without the lock", [(T + "node.rs", "if ok && (match s.locked { None => true, Some(l) => D::id(l.value) == D::id(p.value) }) {", "if ok {")], "whole"),
    ("specification: L29 without the lock", [(T + "node.rs", "if ok && (match s.locked { None => true, Some(l) => l.round <= p.pol || D::id(l.value) == D::id(p.value) }) {", "if ok {")], "whole"),
    ("specification: a skip takes the lock along no more", [(T + "node.rs", "asked: false, timers: ISet::empty(), ..s }\n}", "asked: false, timers: ISet::empty(), locked: None, ..s }\n}")], "whole"),
    ("specification: a decision without a quorum", [(T + "node.rs", "    &&& has_quorum::<D>(c.vals, s.votes, Kind::Precommit, c.height, p.round, Some(D::id(p.value)))\n", "")], "whole"),
    ("specification: a precommit without a polka", [(T + "node.rs", "            &&& has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round, Some(D::id(p.value)))\n            &&& if s.step == Step::Prevote {", "            &&& if s.step == Step::Prevote {")], "whole"),
    ("specification: an earlier polka that is none", [(T + "node.rs", "p.round == s.round && 0 <= p.pol < s.round\n", "p.round == s.round && 0 <= p.pol\n")], "whole"),
    ("specification: a faulty validator speaks for another", [(T + "dist.rs", "    &&& faulty::<D>(y)(m.from())\n", "")], "whole"),

    # ---- a published definition is weakened, and the code may stay as it is ----
    ("definitions: a round certificate may hold other signatures", [(CL, "#[trigger] gs[i] == round_sig::<Ctx>(#[trigger] kv[j]) && belongs::<Ctx>(ty, kv[j])\n",
        "(#[trigger] gs[i]).address == (#[trigger] kv[j]).message.validator_address && belongs::<Ctx>(ty, kv[j])\n")], "in published"),
    ("definitions: a round certificate may list a validator twice", [(CL, "        &&& forall|i: int, j: int| 0 <= i < j < gs.len() ==> (#[trigger] gs[i]).address != (#[trigger] gs[j]).address\n", "")], "in published"),
    ("definitions: a round certificate may leave a validator out", [(CL, "        &&& forall|j: int| 0 <= j < kv.len() && belongs::<Ctx>(ty, #[trigger] kv[j]) ==> round_signers::<Ctx>(y.certificate)(kv[j].message.validator_address)\n", "")], "in published"),
    ("definitions: a vote may change the round certificate at any time", [(CL, "                Some(VKOutput::PrecommitValue(_)) if rv(q) > rv(r) => of_votes::<Ctx>(c1, h, q, q, RoundCertificateType::Skip, vk1.kv(q)),\n                _ => c1 == c0,\n",
        "                Some(VKOutput::PrecommitValue(_)) if rv(q) > rv(r) => of_votes::<Ctx>(c1, h, q, q, RoundCertificateType::Skip, vk1.kv(q)),\n                _ => true,\n")], "in published"),
    ("definitions: a certificate may change the polka certificate kept", [(CL, "    if c0 is Some { c1 == c0 } else {\n", "    if c0 is Some { true } else {\n")], "in published"),
    ("definitions: a certificate may change the polka certificates of other rounds", [(CL, "    &&& forall|q: Round| q != r ==> #[trigger] vk1.polka(q) == vk0.polka(q)\n    &&& polka_poured", "    &&& polka_poured")], "in published"),
    ("definitions: a polka may leave no certificate", [(VK, "NilOrVal::Val(id))) ==> self.polka_certificate is Some\n", "NilOrVal::Val(id))) ==> true\n")], "in published"),
    ("definitions: another height may begin with polka certificates", [(CL, "    &&& forall|r: Round| (#[trigger] vk.polka(r)) is None\n", "")], "in published"),
    ("definitions: the precommit timer may wait for the round to start", [(CL, "    d1.round_state.round == r && d1.round_state.step != Step::Commit && !reached_any",
        "    d1.round_state.round == r && d1.round_state.step != Step::Commit && d1.round_state.step != Step::Unstarted && !reached_any")], "in published"),
    ("definitions: a second proposal for a value may wait", [(CL, "ready_for_vote::<Ctx>(d0.vote_keeper, d0.round_state, p.message)\n            ==> d1.round_state.step != Step::Propose,\n",
        "ready_for_vote::<Ctx>(d0.vote_keeper, d0.round_state, p.message)\n            && first_for::<Ctx>(d0.proposal_keeper, p.message.round, pid::<Ctx>(p.message)) is None ==> d1.round_state.step != Step::Propose,\n")], "in published"),
    ("definitions: a validator may be listed with no evidence", [(EV, "        &&& forall|a: Ctx::Address| (#[trigger] self.map.spec_get(a)) matches Some(v) ==> v@.len() > 0\n", "")], None),
    ("definitions: a certificate may show a signature that nobody gave", [(SH, "        && v.message.validator_address == a && v.signature == sig\n}", "        && v.message.validator_address == a\n}")], "in published"),
    ("definitions: what a refused input brings counts as given", [(SH, "if !eligible::<Ctx>(c, m) { none } else {", "if false { none } else {")], "in published"),
    ("definitions: a stored vote need not be given", [(SH, "    &&& votes_given::<Ctx>(vk, g) && commits_given::<Ctx>(vk, g)", "    &&& commits_given::<Ctx>(vk, g)")], "in published"),
    ("definitions: evidence may show no equivocation", [(SH, " && proposed_twice::<Ctx>(x, a))\n    }\n}\n", ")\n    }\n}\n")], "in published"),
    ("definitions: two votes for one value are evidence", [(EV, "    &&& p.0.message.value != p.1.message.value\n", "")], "in published"),
    ("definitions: a polka for a stray value excuses every rule", [(SE, "    rs.step != Step::Commit ==> {\n        &&& done_decide", "    rs.step != Step::Commit && !astray::<Ctx>(vk, pk, rs.round) ==> {\n        &&& done_decide")], "in published"),
    ("definitions: a polka for a stray value is no excuse for the prevote timer and the lock", [(SE, "    first_for::<Ctx>(pk, r, id) matches Some(x) && x.0.message.pol_round == r\n", "    false\n")], "whole"),
    ("definitions: every value of a round with an irregular proposal is stray", [(SE, "    first_for::<Ctx>(pk, r, id) matches Some(x) && x.0.message.pol_round == r\n",
        "    exists|i: int| 0 <= i < pk.props(r).len() && rv((#[trigger] pk.props(r)[i]).0.message.pol_round) >= rv(r)\n")], "in published"),
    ("definitions: a rule that applied at an earlier step may be left undone", [(SE, "{ self.rs.round == rs.round && self.rs.step == rs.step }", "{ self.rs.round == rs.round }")], "in published"),
    ("definitions: a round that starts with a decision at hand may leave it undone", [(SE, "{ self.rs.round == rs.round && self.rs.step != Step::Unstarted }", "{ self.rs.round == rs.round }")], "in published"),
    ("definitions: a decision in the round that the call began may be left undone if another round was started before", [(SE, "{ self.rs.round == rs.round && self.rs.step != Step::Unstarted }", "{ self.rs.step != Step::Unstarted }")], "in published"),
    ("settled: false at the end of what a round's start finds", [(SE, "    assert(m[j] == d->Some_0);\n    assert(m.contains(d->Some_0));\n    assert(l.contains(d->Some_0));\n}\n",
        "    assert(m[j] == d->Some_0);\n    assert(m.contains(d->Some_0));\n    assert(l.contains(d->Some_0));\n    assert(false);\n}\n")], None),
    ("definitions: a rule that applied in an earlier round may be left undone", [(SE, "{ self.rs.round == rs.round && self.rs.step == rs.step }", "{ self.rs.step == rs.step }")], "in published"),
    ("definitions: what a call leaves undone is not limited", [(CL, "    &&& leaves::<Ctx>(d0, d1)\n", "")], "in published"),
    ("definitions: a call may fail where the state machine has nothing to do", [(CL, "r is Err == (!d1.live() && amounts_to::<Ctx>(d0, msg) is Some)", "r is Ok || !d1.live()")], "in published"),
    ("definitions: a synced decision is nothing for the state machine", [(CL, "        _ => host_due::<Ctx>(msg),\n    }\n}\n\n/// The round state once", "        Input::SyncDecision(_) => None,\n        _ => host_due::<Ctx>(msg),\n    }\n}\n\n/// The round state once")], "in published"),
    ("definitions: without a proposer the round state may change", [(CL, "    d1.round_state == told::<Ctx>(d0, msg) && d1.handed() == d0.handed() && d1.followed() == d0.followed() + received::<Ctx>(msg)\n}\n\n// The calls about evidence",
        "    d1.handed() == d0.handed() && d1.followed() == d0.followed() + received::<Ctx>(msg)\n}\n\n// The calls about evidence")], "in published"),
    ("definitions: the first rule after the messages may be any", [(CL, "    &&& led::<Ctx>(d0, msg, d1.live(), d1.proposer, asked_for::<Ctx>(d0, msg) + more)\n", "")], "in published"),
    ("definitions: nothing is said of the first rule of a synced decision", [(CL, "    live ==> (amounts_to::<Ctx>(d0, msg) matches Some(d) ==>\n", "    live && !(msg is SyncDecision) ==> (amounts_to::<Ctx>(d0, msg) matches Some(d) ==>\n")], "in published"),
    ("L49: a valid proposal is left alone when the first for its value came as invalid, and `amounts_to` says so too", [
        (MO, "/// The polka the proposal names is there, of an earlier round.\n", """/// The round has an invalid proposal for the same value, and this one would be decided.
pub open spec fn passed_over<Ctx: Context>(pk: ProposalKeeper<Ctx>, vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity) -> bool {
    mux_prop::<Ctx>(vk, rs, p, ok) is Some && mux_prop::<Ctx>(vk, rs, p, ok)->Some_0 is ProposalAndPrecommitValue
        && (first_for::<Ctx>(pk, p.round, pid::<Ctx>(p)) matches Some(y) && y.1 == Validity::Invalid && y.0.message != p)
}

/// The polka the proposal names is there, of an earlier round.
"""),
        (CL, "        Input::Proposal(p, ok) => match mux_prop::<Ctx>(vk, rs, p.message, ok) {", "        Input::Proposal(p, ok) => match (if passed_over::<Ctx>(pk, vk, rs, p.message, ok) { None } else { mux_prop::<Ctx>(vk, rs, p.message, ok) }) {"),
        (MUX, "            r == mux_prop::<Ctx>(self.vote_keeper, self.round_state, signed_proposal.message, validity),\n    {\n",
            "            r == (if passed_over::<Ctx>(old(self).proposal_keeper, self.vote_keeper, self.round_state, signed_proposal.message, validity) { None } else { mux_prop::<Ctx>(self.vote_keeper, self.round_state, signed_proposal.message, validity) }),\n    {\n"),
        (MUX, "        let ghost m = signed_proposal.message;\n\n", """        let ghost m = signed_proposal.message;
        let first_is_invalid = match self.proposal_and_validity_for_round_and_value(proposal.round(), proposal.value().id()) {
            Some((q, v)) => !v.is_valid() && !q.message.eq(&proposal),
            None => false,
        };

"""),
        (MUX, "        self.multiplex_proposal(proposal, validity)\n", """        let picked = self.multiplex_proposal(proposal, validity);
        if first_is_invalid && matches!(picked, Some(RoundInput::ProposalAndPrecommitValue(_))) { return None; }
        picked
"""),
        (P + "driver/takes.rs", "        picked == mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok),\n    ensures\n        taken",
            "        picked == (if passed_over::<Ctx>(dr.proposal_keeper, dm.vote_keeper, dm.round_state, p.message, ok) { None } else { mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok) }),\n    ensures\n        taken"),
    ], "whole"),
    ("definitions: a timer may be read from another", [(ST, "        match bit_of(k) { Some(m) => self.bits & m != 0, None => false }\n", "        match bit_of(k) { Some(m) => self.bits & m != 0 || (k == TimeoutKind::Precommit && self.bits & 2u8 != 0), None => false }\n")], "in published"),
    ("definitions: the theorem names no call that catches up", [(EX, "(#[trigger] m.run@.calls[x]) is Process && m.run@.at[x + 1].live() ==> ({", "(#[trigger] m.run@.calls[x]) is CompareVote && m.run@.at[x + 1].live() ==> ({")], "in published"),
    ("top theorem: what the machines show is left open", [(EX, "        lemma_shows_only_given::<Ctx>(ms[i]);\n", "")], None),
    ("shown: false at the end of a proposal's step", [(SH, "            if i < pk0.evidence.pairs(a).len() { assert(pk1.evidence.pairs(a)[i] == pk0.evidence.pairs(a)[i]); }\n        }\n    }\n}\n", "            if i < pk0.evidence.pairs(a).len() { assert(pk1.evidence.pairs(a)[i] == pk0.evidence.pairs(a)[i]); }\n        }\n    }\n    assert(false);\n}\n")], None),
    ("a polka is kept: false at the end", [(FE, "        assert(vs[j].message.value == id);\n    }\n}\n", "        assert(vs[j].message.value == id);\n    }\n    assert(false);\n}\n")], None),
    ("contracts: false at the end of driver_process", [(CO, "            assert(new_rules::<Ctx>(*old(d), m, *d, more));\n        }\n", "            assert(new_rules::<Ctx>(*old(d), m, *d, more));\n        }\n        assert(false);\n")], None),
    ("contracts: false at the end of vote_evidence_reads", [(CO, "    let r = (e.is_empty(), e.len(), e.get(a), e.is_full(a));\n    proof {\n", "    let r = (e.is_empty(), e.len(), e.get(a), e.is_full(a));\n    proof {\n        assert(false);\n")], None),
    ("contracts: false at the end of keeper_applies", [(CO, "    if certified { k.apply_vote_from_certificate(vote, now) } else { k.apply_vote(vote, now) }\n",
        "    let r = if certified { k.apply_vote_from_certificate(vote, now) } else { k.apply_vote(vote, now) };\n    proof { assert(false); }\n    r\n")], None),
    ("contracts: false at the end of polka_certificate_of", [(CO, "            assert(c.polka_signatures@[i] == polka_sig::<Ctx>(those[i]));\n        }\n", "            assert(c.polka_signatures@[i] == polka_sig::<Ctx>(those[i]));\n        }\n        assert(false);\n")], None),
    ("definitions: a keeper may have told more after a certificate", [(CL, "#[trigger] vk1.said(q, o) == (vk0.said(q, o) || (q == r && pour_said", "(vk0.said(q, o) || (q == r && pour_said"),
        (CL, "::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o)))\n}\n", "::<Ctx>(vk0.vals(), vk0.kv(r), vs, now, o))) ==> #[trigger] vk1.said(q, o)\n}\n")], "in published"),
    ("definitions: what a certificate's votes say is not told", [(CL, "        ||| member(vals, vs.last().message.validator_address) && says_of::<Ctx>(vals, pour::<Ctx>(vals, kv, vs), vs.last(), now) == Some(o)\n", "")], "in published"),
    ("definitions: another vote of a certificate may come first", [(CL, "says_of::<Ctx>(vals, pour::<Ctx>(vals, kv, vs), vs.last(), now) == Some(o)", "says_of::<Ctx>(vals, kv, vs.last(), now) == Some(o)")], "in published"),
    ("definitions: what the keeper tells after a certificate is left open", [(CL, "            &&& poured_told::<Ctx>(vk0, vk1, x.round, x.spec_votes(), d0.round_state.round)\n            &&& forall", "            &&& forall")], "in published"),
    ("definitions: a vote that came may be missing", [(ME, "    &&& forall|q: Round| #[trigger] d.vote_keeper.kv(q) == votes_of::<Ctx>(d.me(), ms, q)\n", "")], "in published"),
    ("definitions: a proposal that came may be missing", [(ME, "    &&& forall|q: Round| #[trigger] d.proposal_keeper.props(q) == proposals_of::<Ctx>(d.me(), ms, q)\n", "")], "in published"),
    ("definitions: a commit certificate that came may be missing", [(ME, "    &&& forall|q: Round| #[trigger] d.vote_keeper.commit_certificates.spec_get(q) == commit_of::<Ctx>(d.me(), ms, q)\n", "")], "in published"),
    ("definitions: only the last inputs count as brought", [(ME, "        let kv = votes_of::<Ctx>(c, ms.drop_last(), q);\n", "        let kv = votes_of::<Ctx>(c, if ms.len() > 9 { Seq::empty() } else { ms.drop_last() }, q);\n")], "in published"),
    ("definitions: a vote counts as brought if a round has room for it", [(ME, "v.message.round == q && member(c.vals, v.message.validator_address) { added", "v.message.round == q && kv.len() < 1000 && member(c.vals, v.message.validator_address) { added")], "in published"),
    ("definitions: the first commit certificate for a round is the one that counts", [(ME, "x.round == q { Some(x) } else { commit_of::<Ctx>(c, ms.drop_last(), q) },", "x.round == q && commit_of::<Ctx>(c, ms.drop_last(), q) is None { Some(x) } else { commit_of::<Ctx>(c, ms.drop_last(), q) },")], "in published"),
    ("definitions: a polka certificate may be lost in a call", [(ME, "    &&& forall|q: Round| (#[trigger] a.vote_keeper.polka(q)) is Some ==> b.vote_keeper.polka(q) == a.vote_keeper.polka(q)\n", "")], "in published"),
    ("definitions: evidence may be lost in a call", [(ME, "    &&& !(k is TakeVoteEvidence) ==> forall|x: Ctx::Address| (#[trigger] a.vote_keeper.evidence", "    &&& k is Process ==> forall|x: Ctx::Address| (#[trigger] a.vote_keeper.evidence")], "in published"),
    ("definitions: a keeper is sound though it told of a skip to another round", [(VK, "        Output::SkipRound(q) => q == r && skips::<Ctx>(vals, kv),\n", "        Output::SkipRound(q) => skips::<Ctx>(vals, kv),\n")], "in published"),
    ("definitions: another valid value of the same round may take the place of the first", [(EX, "|| same_at::<Ctx>(l, b.valid->Some_0))\n        &&& a.decision is Some ==> b.decision == a.decision\n    })\n}\n", "|| l.round == b.valid->Some_0.round)\n        &&& a.decision is Some ==> b.decision == a.decision\n    })\n}\n")], "in published"),
    ("definitions: one round is enough for the same valid value", [(EX, "{ a.round == b.round && a.value.spec_id() == b.value.spec_id() }", "{ a.round == b.round }")], "in published"),
    ("top theorem: two valid values of one round are not compared", [(EX, "            lemma_one_valid::<Ctx>(m, x, z);\n", "")], None),
    ("top theorem: a valid value's polka is not read off the log", [(EX, "    gl::theorem_log_refines_from::<Tm<Sh<Ctx>>>(s, l, Who::Correct(d.me()));\n", "")], None),
    ("top theorem: false at the end of the comparison of two valid values", [(EX, "Kind::Prevote, c.height, w.round, Some(w.value.spec_id()));\n}\n", "Kind::Prevote, c.height, w.round, Some(w.value.spec_id()));\n    assert(false);\n}\n")], None),
    ("specification: after its precommit a process takes any valid proposal of the round for the valid value", [(T + "node.rs", "            &&& has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round, Some(D::id(p.value)))\n            &&& if s.step == Step::Prevote {", "            &&& s.step == Step::Prevote ==> has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, s.round, Some(D::id(p.value)))\n            &&& if s.step == Step::Prevote {")], "whole"),
    ("top theorem: what the machines hold is left open", [(EX, "        lemma_forgets_nothing::<Ctx>(ms[i]);\n", "")], None),
    ("memory: false at the end of an input that is taken in", [(ME, "            _ => {},\n        }\n    }\n}\n", "            _ => {},\n        }\n    }\n    assert(false);\n}\n")], None),
    ("memory: false at the end for a machine", [(ME, "        lemma_remembers::<Ctx>(r.at[x], r.calls[x], r.at[x + 1]);\n    }\n}\n", "        lemma_remembers::<Ctx>(r.at[x], r.calls[x], r.at[x + 1]);\n    }\n    assert(false);\n}\n")], None),
    ("told: false at the end of a certificate's vote", [(MUX, "        if q != r { assert(k1.said(q, o) == k.said(q, o)); }\n    }\n}\n", "        if q != r { assert(k1.said(q, o) == k.said(q, o)); }\n    }\n    assert(false);\n}\n")], None),
    ("contracts: false at the end of machine_applies", [(CO, "    if as_method { s.apply(ctx, &info, x) } else { super::state_machine::state_machine::apply(ctx, s, &info, x) }\n",
        "    let t = if as_method { s.apply(ctx, &info, x) } else { super::state_machine::state_machine::apply(ctx, s, &info, x) };\n    proof { assert(false); }\n    t\n")], None),
    ("contracts: false at the end of count_replace", [(CO, "    c.replace(from, to, weight, Ghost(vals), Ghost(kv), Ghost(v))\n", "    c.replace(from, to, weight, Ghost(vals), Ghost(kv), Ghost(v));\n    proof { assert(false); }\n")], None),
    ("contracts: false at the end of round_votes_replace", [(CO, "    c.replace_vote(typ, from, to, weight, Ghost(vals), Ghost(kv), Ghost(v))\n", "    c.replace_vote(typ, from, to, weight, Ghost(vals), Ghost(kv), Ghost(v));\n    proof { assert(false); }\n")], None),
    ("contracts: false at the end of round_add", [(CO, "    p.add(vote, weight, certified, Ghost(vals))\n", "    let r = p.add(vote, weight, certified, Ghost(vals));\n    proof { assert(false); }\n    r\n")], None),
    ("contracts: false at the end of lines_of_proposing", [(CO, "    (propose_valid_or_get_value(ctx, a, me), schedule_timeout_propose(b), propose(ctx, s, v, me))\n",
        "    let t = (propose_valid_or_get_value(ctx, a, me), schedule_timeout_propose(b), propose(ctx, s, v, me));\n    proof { assert(false); }\n    t\n")], None),
    ("contracts: false at the end of weights_sub", [(CO, "    w.sub(v, by)\n", "    let r = w.sub(v, by);\n    proof { assert(false); }\n    r\n")], None),
    ("a function the driver does not use answers wrongly: `combined_weight` counts the prevotes alone", [
        (RV, "        ensures r == tally::<Ctx>(vals, kv, VoteType::Prevote, *value) + tally::<Ctx>(vals, kv, VoteType::Precommit, *value),\n", "        ensures r == tally::<Ctx>(vals, kv, VoteType::Prevote, *value),\n"),
        (RV, "        self.prevotes.get(value) + self.precommits.get(value)\n", "        self.prevotes.get(value)\n")], "whole"),
    ("L55: the public `round_skip` drops the valid value, and the state machine skips by a function of its own, which is right", [
        (SM, "        (_, Input::TimeoutPrecommit) if this_round => {\n            round_skip(", "        (_, Input::TimeoutPrecommit) if this_round => {\n            skip_on("),
        (SM, "        (_, Input::SkipRound(round)) if state.round.lt(&round) => {\n            round_skip(", "        (_, Input::SkipRound(round)) if state.round.lt(&round) => {\n            skip_on("),
        (SM, "pub fn round_skip<Ctx: Context>(state: State<Ctx>, round: Round) -> (t: Transition<Ctx>)\n", """pub fn round_skip<Ctx: Context>(state: State<Ctx>, round: Round) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, valid: None, ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
    skip_on(State { valid: None, ..state }, round)
}

pub(crate) fn skip_on<Ctx: Context>(state: State<Ctx>, round: Round) -> (t: Transition<Ctx>)
""")], "whole"),
    # What Verus does not see (stated.py). The wrong ports of review round 4 have three more
    ("gate: a build without debug assertions has a threshold of its own, which rounds", [
        (TY, "    // [port, T8]\n    pub fn is_met(&self, weight: VotingPower, total: VotingPower) -> (b: bool)\n", """    #[cfg(not(debug_assertions))]
    pub fn is_met(&self, weight: VotingPower, total: VotingPower) -> (b: bool)
    { weight > total / self.denominator * self.numerator }

    // [port, T8]
    #[cfg(debug_assertions)]
    pub fn is_met(&self, weight: VotingPower, total: VotingPower) -> (b: bool)
""")], "gate"),
    ("gate: a function outside `verus!` gives the driver an input and drops what it hands out", [
        (MA, "/// The log only grows.\n", """} // verus!

impl<Ctx: Context> Machine<Ctx> {
    pub fn process_quietly(&mut self, msg: Input<Ctx>) { let _ = self.driver.process(msg); }
}

verus! {

/// The log only grows.
""")], "gate"),
] + WRONG_PORTS

# Independent review follow-up. The reference is checked separately from the executed code.
CASES += [
    ("views: interpret an arbitrary non-nil vote ID as nil", [
        (P + "view.rs", "NilOrVal::Val(x) => Some(x)", "NilOrVal::Val(x) => None")], "in published"),
    ("views: forbid every output sequence, even a correct one", [
        (P + "driver/output.rs", "os == raise_all::<Ctx>(h, xs) && lower_all::<Ctx>(os) == xs",
         "false && os == raise_all::<Ctx>(h, xs) && lower_all::<Ctx>(os) == xs")], "in published"),
    ("views: exclude a driver with a lock from the invariant", [
        (CL, "        &&& self.held()\n        &&& self.pending_inputs@.len() == 0",
         "        &&& self.held() && self.round_state.locked is None\n        &&& self.pending_inputs@.len() == 0")], "in published"),
    ("views: allow a stale last precommit in the driver invariant", [
        (CL, "        &&& last_ok::<Ctx>(self.last_precommit, VoteType::Precommit, c, s, 3)\n", "")], "in published"),
    ("reference: count the vote from the prior votes without adding the vote", [
        (VK, "    let say = says_of::<Ctx>(k.vals(), added::<Ctx>(k.kv(r), v, over), v, now);\n    if member(k.vals(),",
         "    let say = says_of::<Ctx>(k.vals(), k.kv(r), v, now);\n    if member(k.vals(),")], "in published"),
    ("reference: ignore the prefix of inputs in a vote tally", [
        (ME, "    let prev = votes_of::<Ctx>(c, ms, r);", "    let prev = votes_of::<Ctx>(c, Seq::empty(), r);")], "in memory"),
    ("reference: take in a vote of a nonmember", [
        (CL, "Input::Vote(v) => v.message.height == c.height && member(c.vals, v.message.validator_address),",
         "Input::Vote(v) => v.message.height == c.height,")], "in published"),
    ("reference: skip the history comparison on the first call", [
        (ME, "0 <= x < r.calls.len() ==> counted_prefix::<Ctx>", "0 < x < r.calls.len() ==> counted_prefix::<Ctx>")], "in published"),
]

# The Vote trait has a different equality law from payload retention.
REF = P + "reference.rs"
CASES += [
    ("vote evidence: pair insertion uses structural equality on the first side", [
        (EV, "matches_vote(e, &existing)", "e.eq(&existing)")], None),
    ("vote evidence: the membership search compares extensions", [
        (VK, "matches_vote(e, vote) || matches_vote(c, vote)", "e.eq(vote) || c.eq(vote)")], None),
    ("vote evidence: the comparison and its contract both erase the outer signature", [
        (EV, " && x.signature.eq(&y.signature)", ""),
        (EV, " && x.signature == y.signature", "")], "in published"),
    ("vote evidence: the comparison and its contract both require an equal extension", [
        (EV, " && x.signature.eq(&y.signature)", " && x.signature.eq(&y.signature) && a.extension.eq(&b.extension)"),
        (EV, " && x.signature == y.signature", " && x.signature == y.signature && x.message.extension == y.message.extension")], "in published"),
    ("value agreement: remove the identifier law from the conclusion", [
        (EX, "        unique_ids::<Ctx>() ==> agree_values::<Ctx>(ms),", "        agree_values::<Ctx>(ms),")], None),
    ("value agreement: require constant identifiers for the corollary", [
        (EX, "#[trigger] b.spec_id() ==> a == b", "#[trigger] b.spec_id() && a == b")], "in published"),
    ("reference: discard announcements made by commit certificates", [
        (ME, "Input::CommitCertificate(x) => q == x.round && pour_said", "Input::CommitCertificate(x) => false && q == x.round && pour_said")], "in published"),
    ("reference: allow a repeated announcement to select a new action", [
        (ME, "Some(o) if !(h.announced)(v.message.round, o) => Some(o)", "Some(o) => Some(o)")], "in published"),
    ("reference: treat every named proposer as a member", [
        (ME, "who matches Some(p) && member(c.vals, p)", "who is Some")], "in published"),
    ("reference: ignore the certificate ID when predicting a refusal", [
        (ME, "matches Some(x) && x.value_id == pid::<Ctx>(p)", "is Some")], "in published"),
    ("reference: ignore the remaining batch when changing steps", [
        (REF, "feed_one::<Ctx>(b, w, rest[0]), rest.skip(1)", "feed_one::<Ctx>(b, w, rest[0]), Seq::empty()")], "in published"),
    ("reference: an early precommit timeout leaves the round unchanged", [
        (REF, "round: after(s.round), step: Step::Unstarted", "round: s.round, step: Step::Unstarted")], "in published"),
]

# Input restrictions and independent equations, including pairs outside any driver run.
CASES += [
    ("definitions: require a present round for two distinct proposals", [
        (PK, "    &&& p.0.message != p.1.message",
         "    &&& p.0.message != p.1.message\n    &&& p.0.message.round != Round::Nil")], "in published"),
    ("host: use the visible round for a value reply after a proposer error", [
        (CL, "s.step == n::Step::Propose && rv(r) == s.round ==> s.asked",
         "s.step == n::Step::Propose && r == d.round_state.round ==> s.asked")], "in published"),
    ("definitions: require a present round for a conflicting vote pair", [
        (EV, "    &&& p.0.message.value != p.1.message.value",
         "    &&& p.0.message.value != p.1.message.value\n    &&& p.0.message.round != Round::Nil")], "in published"),
    ("definitions: reject a lifted commit with no signatures", [
        (CL, "    &&& y.certificate.round_signatures@ == commit_sigs::<Ctx>(x)",
         "    &&& y.certificate.round_signatures@ == commit_sigs::<Ctx>(x) && x.commit_signatures@.len() > 0")], "in published"),
    ("definitions: reject a lifted polka with no signatures", [
        (CL, "    &&& y.certificate.round_signatures@ == polka_sigs::<Ctx>(x)",
         "    &&& y.certificate.round_signatures@ == polka_sigs::<Ctx>(x) && x.polka_signatures@.len() > 0")], "in published"),
    ("definitions: require a keeper announcement for every vote stamp", [
        (CL, "#[trigger] vote_applied::<Ctx>(vk0, vk1, v, r, false, o) && {",
         "#[trigger] vote_applied::<Ctx>(vk0, vk1, v, r, false, o) && o is Some && {")], "in published"),
]

# F2: upstream's code in place of the port's fix, and another fix.
CASES += [
    ("F2: upstream's code put back", [(PK, SAME_PROPOSAL, "")], None),
    # The internal contracts then say what upstream's code does. Only what is claimed of the evidence can tell.
    ("F2: upstream's code put back, with its contracts", [
        (PK, SAME_PROPOSAL, ""), (PK, SAME_ENSURES, UPSTREAM_ENSURES),
        (PK, "|| after.len() <= 1 || after[0].0.message == p.message {", "|| after.len() <= 1 {"),
        (P + "published.rs", "|| after.len() <= 1 || after[0].0.message == p.message {", "|| after.len() <= 1 {")], "whole"),
    ("F2: another fix, where the stored proposal is found", [
        (PK, SAME_PROPOSAL, ""), (PK, SAME_ENSURES, UPSTREAM_ENSURES),
        (PK, "        self.check_equivocation(proposal)\n", """        if let Some(first) = self.get_first_proposal() {
            if first.message.eq(&proposal.message) { return StoreProposalResult::Stored; }
        }
        self.check_equivocation(proposal)
""")], "ok"),
]
