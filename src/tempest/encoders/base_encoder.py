# Copyright (C) 2025 PSO Unit, Fondazione Bruno Kessler
# This file is part of TemPEST.
#
# TemPEST is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# TemPEST is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program. If not, see <https://www.gnu.org/licenses/>.
#

import warnings
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable
from fractions import Fraction
from functools import cache
from itertools import chain, product
from typing import Any, cast

import pysmt
import pysmt.environment
import pysmt.solvers.solver
import pysmt.typing
import unified_planning as up
from pysmt.fnode import FNode as SMTFNode
from pysmt.optimization.goal import MaxSMTGoal, MinimizationGoal
from unified_planning.engines import CompilationKind
from unified_planning.exceptions import UPNoSuitableEngineAvailableException
from unified_planning.model import (
    Action,
    DurativeAction,
    Effect,
    Fluent,
    FNode,
    GlobalEndTiming,
    InstantaneousAction,
    MinimizeActionCosts,
    Parameter,
    Problem,
    StartTiming,
    TimeInterval,
    Timing,
)
from unified_planning.model.expression import Expression
from unified_planning.model.fluent import get_all_fluent_exp
from unified_planning.model.types import domain_item, domain_size
from unified_planning.model.walkers import AnyGetter, Simplifier
from unified_planning.plans import SequentialPlan, TimeTriggeredPlan

from tempest.converter import SMTConverter
from tempest.encoders.symbol_encoder import SymbolEncoder

# An Event is a tuple made of:
#   The action of the mutex (Action), if None is a TIL
#   The Timing in the Action/Problem
#   The FrozenSet of conditions
#   The FrozenSet of effects
Event = tuple[Action | None, Timing, frozenset[FNode], frozenset[Effect]]

# A Toucher is a tuple made of:
#   The action containing the effect (None if it is a timed effect)
#   The timing of the effect in the action (None if it is an InstantaneousAction)
#   The Effect "touching" the correct fluent (the modified fluent)
Toucher = tuple[Action | None, Timing | None, Effect]


class _IrrationalModel(Exception):
    """The model assigns an algebraic (irrational) value, which a UP plan cannot hold."""


class BaseEncoder(ABC):
    def __init__(
        self,
        problem: Problem,
        pysmt_env: pysmt.environment.Environment,
        epsilon: Fraction | None = None,
        optimal: bool = False,
        ground_abstract_step: bool = True,
        grounder_name: str | None = None,
        secondary_objective: str | None = "weighted",
    ):
        self.problem = problem
        self.actions = self._valid_actions(problem)
        self.epsilon = epsilon
        self.simplifier = Simplifier(problem.environment, problem)
        self.param_getter: AnyGetter[FNode] = AnyGetter(lambda x: x.is_parameter_exp())
        self.em = self.problem.environment.expression_manager
        self.pysmt_env = pysmt_env
        self.mgr = self.pysmt_env.formula_manager
        self.optimal = optimal
        self.ground_abstract_step = ground_abstract_step
        self.secondary_objective = secondary_objective
        grounded_problem = problem
        self.map_back_action_instance = lambda x: x
        if ground_abstract_step and optimal:
            try:
                with self.problem.environment.factory.Compiler(
                    name=grounder_name,
                    compilation_kind=CompilationKind.GROUNDING,
                    problem_kind=problem.kind,
                ) as grounder:
                    comp_res = grounder.compile(problem, CompilationKind.GROUNDING)
                    grounded_problem = comp_res.problem
                    self.map_back_action_instance = comp_res.map_back_action_instance
            except UPNoSuitableEngineAvailableException:
                warnings.warn(
                    "There are no grounders for this problem so the ground_abstract_step is disabled in this solve call",
                    UserWarning,
                    stacklevel=2,
                )
                self.ground_abstract_step = False

        self.abstract_step_actions = (
            grounded_problem.actions if self.ground_abstract_step else self.actions
        )
        self.abstract_step_metrics = grounded_problem.quality_metrics
        self.fluent_mod_var: dict[Any, Any] = {}

        self.converters: dict[Any, Any] = {}

        self.objects = {}
        self.map_back_objects = {}
        i = 0
        for ut in problem.user_types:
            for obj in problem.objects(ut):
                self.objects[obj] = i
                self.map_back_objects[i] = obj
                i += 1

        self.static_fluents = problem.get_static_fluents()

        self.symenc = SymbolEncoder(self.objects, self.pysmt_env)

        self.touchers: dict[Fluent, dict[FNode, list[Toucher]]] = self._get_touchers(
            problem
        )
        self.abstract_step_touchers: dict[Fluent, dict[FNode, list[Toucher]]] = (
            self.touchers
        )
        if ground_abstract_step:
            self.abstract_step_touchers = self._get_touchers(grounded_problem)

        self._mutex_couples = self._get_mutex_couples()

    def _valid_actions(self, problem: Problem) -> list[Action]:
        valid_actions = []
        objects_cache: dict[Any, Any] = {}
        for action in problem.actions:
            valid_action = True
            for ut_parameter in filter(
                lambda t: t.type.is_user_type(), action.parameters
            ):
                objects = objects_cache.get(ut_parameter.type)
                if objects is None:
                    objects = list(problem.objects(ut_parameter.type))
                    objects_cache[ut_parameter.type] = objects

                if not objects:
                    valid_action = False
                    break

            if valid_action:
                valid_actions.append(action)
            else:
                warnings.warn(
                    f"No grounded action found for {action.name}",
                    UserWarning,
                    stacklevel=2,
                )
        return valid_actions

    def converter(self, i: int, w: int | None, scope: Action | None) -> SMTConverter:
        key = (None, i, w) if scope is None else (scope.name, i, w)
        try:
            return self.converters[key]
        except KeyError:
            c = SMTConverter(
                i=i,
                w=w,
                symenc=self.symenc,
                pysmt_env=self.pysmt_env,
                problem=self.problem,
                objects=self.objects,
                static_fluents=self.static_fluents,
                scope=scope,
            )
            self.converters[key] = c
            return c

    def to_smt(
        self,
        phi: FNode,
        i: int,
        w: int | None = None,
        scope: Action | None = None,
    ) -> SMTFNode:
        if w is None:
            w = i
        return self.converter(i, w, scope).to_smt(phi)

    def t(self, i: int) -> SMTFNode:
        if i == 0:
            return self.mgr.Real(-1)
        return self.symenc.t(i)

    def t_a(self, a: Action, h: int | None) -> SMTFNode:
        return self.symenc.t_a(a, h)

    def t_last(self) -> SMTFNode:
        return self.symenc.t_last()

    def a(self, action: Action, i: int) -> SMTFNode:
        return self.symenc.action(action, i)

    def param(self, action: Action, parameter: Parameter, i: int) -> SMTFNode:
        return self.symenc.parameter(action, parameter, i)

    def dur(self, action: Action, i: int) -> SMTFNode:
        return self.symenc.duration(action, i)

    def encode_tp(
        self,
        action: Action,
        t: Timing,
        i: int,
        h: int | None,
        abstract: bool = False,
    ) -> SMTFNode:
        smt_t = (
            self.t(i)
            if (h is None and not abstract) or (h is not None and i < h)
            else self.t_a(action, h)
        )
        smt_dur = self.dur(action, i)
        if t.is_from_start():
            tp = self.mgr.Plus(smt_t, self.mgr.Real(t.delay)) if t.delay != 0 else smt_t
        else:
            if t.delay != 0:
                tp = self.mgr.Plus(smt_t, smt_dur, self.mgr.Real(t.delay))
            else:
                tp = self.mgr.Plus(smt_t, smt_dur)
        return tp

    def encode_problem_tp(self, t: Timing, h: int | None) -> SMTFNode:
        if t.is_from_start():
            return self.mgr.Real(t.delay)
        else:
            assert t.delay == 0
            return self.t_last() if h is None else self.t(h - 1)

    def encode_effect(
        self, action: Action | None, e: Effect, i: int, w: int
    ) -> SMTFNode:
        # The fluent is assigned in the current state (i)
        smt_f = self.to_smt(e.fluent, i, w, scope=action)
        # The value expression is evaluated in the previous state (i-1)
        smt_v = self.to_smt(e.value, i - 1, w, scope=action)
        # The condition is evaluated in the previous state
        smt_c = self.to_smt(e.condition, i - 1, w, scope=action)

        if e.is_increase():
            smt_v = self.mgr.Plus(self.to_smt(e.fluent, i - 1, w, scope=action), smt_v)
        elif e.is_decrease():
            smt_v = self.mgr.Minus(self.to_smt(e.fluent, i - 1, w, scope=action), smt_v)
        elif not e.is_assignment():
            raise NotImplementedError

        return self.mgr.Implies(smt_c, self.mgr.EqualsOrIff(smt_f, smt_v))

    def encode_effects(
        self,
        action: Action | None,
        t: Timing,
        le: Iterable[Effect],
        i: int,
        w: int,
        h: int | None,
    ) -> SMTFNode:
        if action is None:
            assert t.is_from_start()
            smt_tp = self.encode_problem_tp(t, None)
        else:
            smt_tp = self.encode_tp(action, t, w, h)
        eff = [self.mgr.Equals(self.t(i), smt_tp)]
        eff.extend(self.encode_effect(action, e, i, w) for e in le)
        return self.mgr.And(eff)

    def encode_condition_or_goal(
        self,
        action: Action | None,
        it: TimeInterval,
        c: FNode,
        i: int,
        w: int,
        h: int | None,
    ) -> SMTFNode:
        if action is None:
            smt_tp_1 = self.encode_problem_tp(it.lower, h)
            smt_tp_2 = self.encode_problem_tp(it.upper, h)
        else:
            smt_tp_1 = self.encode_tp(action, it.lower, w, h)
            smt_tp_2 = self.encode_tp(action, it.upper, w, h)

        non_empty_interval_operand: Callable[[SMTFNode, SMTFNode], SMTFNode] = (
            self.mgr.GE
        )
        if it.is_left_open() or it.is_right_open():
            non_empty_interval_operand = self.mgr.GT
        if self._is_never_empty_interval(it):
            # adding True instead of a trivially True expression (e.g. 5 > 3)
            non_empty_interval_operand = lambda x, y: self.mgr.TRUE()

        if self._is_always_empty_interval(it):
            return self.mgr.TRUE()
        elif it.lower == it.upper:
            smt_tp = smt_tp_1
            cond = self.mgr.And(
                self.mgr.LT(self.t(i - 1), smt_tp), self.mgr.GE(self.t(i), smt_tp)
            )
            formula = self.mgr.Implies(cond, self.to_smt(c, i - 1, w, scope=action))
        elif it.is_left_open():  # open and left open are the same
            cond_1 = self.mgr.And(
                self.mgr.LE(self.t(i - 1), smt_tp_1),
                self.mgr.GT(self.t(i), smt_tp_1),
                non_empty_interval_operand(smt_tp_2, smt_tp_1),
            )
            formula_1 = self.mgr.Implies(cond_1, self.to_smt(c, i - 1, w, scope=action))
            cond_2 = self.mgr.And(
                self.mgr.LT(self.t(i), smt_tp_2), self.mgr.GT(self.t(i), smt_tp_1)
            )
            formula_2 = self.mgr.Implies(cond_2, self.to_smt(c, i, w, scope=action))
            formula = self.mgr.And(formula_1, formula_2)
        else:  # closed and right open are the same
            cond_1 = self.mgr.And(
                self.mgr.LT(self.t(i - 1), smt_tp_1),
                self.mgr.GE(self.t(i), smt_tp_1),
                non_empty_interval_operand(smt_tp_2, smt_tp_1),
            )
            formula_1 = self.mgr.Implies(cond_1, self.to_smt(c, i - 1, w, scope=action))
            cond_2 = self.mgr.And(
                self.mgr.LT(self.t(i), smt_tp_2), self.mgr.GE(self.t(i), smt_tp_1)
            )
            formula_2 = self.mgr.Implies(cond_2, self.to_smt(c, i, w, scope=action))
            formula = self.mgr.And(formula_1, formula_2)

        return formula

    def _is_always_empty_interval(self, interval: TimeInterval) -> bool:
        lower, upper = interval.lower, interval.upper
        if lower.is_from_start() != upper.is_from_start():
            # One is from start and the other from end
            return False
        elif interval.is_left_open() or interval.is_right_open():
            return lower.delay >= upper.delay
        else:
            return lower.delay > upper.delay

    def _is_never_empty_interval(self, interval: TimeInterval) -> bool:
        lower, upper = interval.lower, interval.upper
        if lower.is_from_start() != upper.is_from_start():
            # One is from start and the other from end
            return False
        elif interval.is_left_open() or interval.is_right_open():
            return lower.delay < upper.delay
        else:
            return lower.delay <= upper.delay

    def encode_action_duration(self, action: DurativeAction, i: int) -> SMTFNode:
        smt_dur = self.dur(action, i)
        duration = action.duration
        smt_lower = self.to_smt(duration.lower, i - 1, i, scope=action)
        smt_upper = self.to_smt(duration.upper, i - 1, i, scope=action)
        terms = []
        if duration.is_left_open():
            terms.append(self.mgr.GT(smt_dur, smt_lower))
        else:
            terms.append(self.mgr.GE(smt_dur, smt_lower))
        if duration.is_right_open():
            terms.append(self.mgr.LT(smt_dur, smt_upper))
        else:
            terms.append(self.mgr.LE(smt_dur, smt_upper))
        return self.mgr.And(terms)

    def encode_instantaneous_action(
        self, action: InstantaneousAction, i: int
    ) -> SMTFNode:
        smt_a = self.a(action, i)

        # Encode preconditions
        terms = [self.to_smt(p, i - 1, i, scope=action) for p in action.preconditions]
        # Encode effects
        terms.extend(self.encode_effect(action, e, i, i) for e in action.effects)

        return self.mgr.Implies(smt_a, self.mgr.And(terms))

    def encode_frame_axiom(self, i: int, h: int | None) -> SMTFNode:
        res = []
        for f in self.problem.fluents:
            if f in self.static_fluents:
                continue
            for f_exp in get_all_fluent_exp(self.problem, f):
                smt_f0 = self.symenc.fluent(f_exp.fluent(), tuple(f_exp.args), i - 1)
                smt_f1 = self.symenc.fluent(f_exp.fluent(), tuple(f_exp.args), i)
                eq = self.mgr.EqualsOrIff(smt_f0, smt_f1)
                cond = self.mgr.Not(
                    eq
                )  # The fluent changes its value between step i-1 and i
                disjunctions = []  # List of possible events that can change the value
                fluent_dict = self.touchers.get(f, {})
                for a, t, e in chain(*fluent_dict.values()):
                    if a is None:  # Timed effect
                        assert t is not None
                        conj = [
                            self.mgr.Equals(self.t(i), self.encode_problem_tp(t, h))
                        ]
                        conj.append(self.to_smt(e.condition, i - 1))
                        trivially_false = False
                        for z, arg in enumerate(e.fluent.args):
                            p = self.to_smt(arg, i, scope=a)
                            va = self.to_smt(f_exp.arg(z), 0)
                            if p.is_constant() and va.is_constant():
                                if p != va:
                                    trivially_false = True
                                    break
                                # Do not add trivially true conjuncts
                            else:
                                conj.append(self.mgr.Equals(p, va))
                        if not trivially_false:
                            disjunctions.append(self.mgr.And(conj))
                    elif t is None or (
                        t.is_from_start() and t.delay == 0
                    ):  # Effect at start
                        conj = [self.a(a, i)]
                        conj.append(self.to_smt(e.condition, i - 1, i, scope=a))
                        trivially_false = False
                        for z, arg in enumerate(e.fluent.args):
                            p = self.to_smt(arg, i, scope=a)
                            va = self.to_smt(f_exp.arg(z), 0, scope=a)
                            if p.is_constant() and va.is_constant():
                                if p != va:
                                    trivially_false = True
                                    break
                                # Do not add trivially true conjuncts
                            else:
                                conj.append(self.mgr.Equals(p, va))
                        if not trivially_false:
                            disjunctions.append(self.mgr.And(conj))
                    else:
                        for w in range(1, i + 1):
                            conj = [self.a(a, w)]
                            conj.append(self.to_smt(e.condition, i - 1, w, scope=a))
                            conj.append(
                                self.mgr.Equals(self.t(i), self.encode_tp(a, t, w, h))
                            )
                            trivially_false = False
                            for z, arg in enumerate(e.fluent.args):
                                p = self.to_smt(arg, w, scope=a)
                                va = self.to_smt(f_exp.arg(z), 0, scope=a)
                                if p.is_constant() and va.is_constant():
                                    if p != va:
                                        trivially_false = True
                                        break
                                    # Do not add trivially true conjuncts
                                else:
                                    conj.append(self.mgr.Equals(p, va))
                            if not trivially_false:
                                disjunctions.append(self.mgr.And(conj))
                if len(disjunctions) == 0:  # No events => no changes
                    res.append(eq)
                elif len(disjunctions) == 1:
                    res.append(self.mgr.Implies(cond, disjunctions[0]))
                else:
                    res.append(self.mgr.Implies(cond, self.mgr.Or(disjunctions)))
                    # Only one is possible
                    res.extend(
                        self.mgr.Not(self.mgr.And(disjunctions[x], disjunctions[y]))
                        for x in range(len(disjunctions))
                        for y in range(x + 1, len(disjunctions))
                    )
        return self.mgr.And(res)

    def is_mutex(
        self,
        a_precond: Iterable[FNode],
        a_effects: Iterable[Effect],
        b_precond: Iterable[FNode],
        b_effects: Iterable[Effect],
    ) -> list[tuple[FNode, FNode]]:
        a_p: dict[Any, list] = {}
        for p in a_precond:
            for x in self._get_sorted_free_vars(p):
                a_p.setdefault(x.fluent(), []).append(x)

        b_p: dict[Any, list] = {}
        for p in b_precond:
            for x in self._get_sorted_free_vars(p):
                b_p.setdefault(x.fluent(), []).append(x)

        def add_red_fluents(p: dict[Any, list], effect: Effect) -> None:
            for x in chain(
                *map(
                    self._get_sorted_free_vars,
                    (effect.condition, effect.fluent, effect.value),
                )
            ):
                p.setdefault(x.fluent(), []).append(x)

        a_e: dict[Any, list] = {}
        for e in a_effects:
            a_e.setdefault(e.fluent.fluent(), []).append(e.fluent)
            add_red_fluents(a_p, e)

        b_e: dict[Any, list] = {}
        for e in b_effects:
            b_e.setdefault(e.fluent.fluent(), []).append(e.fluent)
            add_red_fluents(b_p, e)

        clauses = []
        for s1, s2 in ((a_p, b_e), (a_e, b_p), (a_e, b_e)):
            for f in set(s1.keys()).intersection(set(s2.keys())):
                a_f_exp = s1[f]
                b_f_exp = s2[f]
                for f1, f2 in product(a_f_exp, b_f_exp):
                    clauses.append((f1, f2))

        return clauses

    def encode_non_self_overlapping(self, i: int) -> SMTFNode:
        res = []
        for act in self.actions:
            if not isinstance(act, DurativeAction):
                continue
            a_i = self.a(act, i)
            a_i_params = tuple(self.param(act, p, i) for p in act.parameters)
            for j in range(1, i):
                a_j = self.a(act, j)
                a_j_params = tuple(self.param(act, p, j) for p in act.parameters)

                same_parameters = self.mgr.And(
                    (
                        self.mgr.EqualsOrIff(a_i_p, a_j_p)
                        for a_i_p, a_j_p in zip(a_i_params, a_j_params, strict=True)
                    )
                )
                actions_and_same_parameters = self.mgr.And(a_i, a_j, same_parameters)

                end_a_j = self.mgr.Plus(self.t(j), self.dur(act, j))
                start_a_i = self.t(i)
                end_a_j_before_start_a_i = self.mgr.LE(end_a_j, start_a_i)

                res.append(
                    self.mgr.Implies(
                        actions_and_same_parameters, end_a_j_before_start_a_i
                    )
                )
        return self.mgr.And(res)

    def initial_state(self) -> SMTFNode:
        res = []
        for f, v in self.problem.initial_values.items():
            smt_f = self.to_smt(f, 0)
            smt_v = self.to_smt(v, 0)
            res.append(self.mgr.EqualsOrIff(smt_f, smt_v))
        res.extend(self.symenc.type_constraints.get(0, []))
        return self.mgr.And(res)

    def extract_plan(
        self, model: pysmt.solvers.solver.Model, h: int
    ) -> SequentialPlan | TimeTriggeredPlan:
        def value(sym: SMTFNode) -> Any:
            v = model.get_value(sym)
            if v.is_algebraic_constant():
                raise _IrrationalModel(f"{sym} = {v}")
            return v.constant_value()

        res = []
        for i in range(1, h):
            t = value(self.t(i))
            for a in self.actions:
                if model.get_py_value(self.a(a, i)):
                    d = (
                        value(self.dur(a, i))
                        if isinstance(a, up.model.DurativeAction)
                        else None
                    )
                    params = []
                    for p in a.parameters:
                        pv = value(self.symenc.parameter(a, p, i))
                        if p.type.is_user_type():
                            assert pv.denominator == 1
                            pv = self.map_back_objects[pv.numerator]
                        elif p.type.is_int_type():
                            assert pv.denominator == 1
                            pv = pv.numerator
                        params.append(pv)
                    res.append((t, a(*params), d))
        if self.problem.kind.has_continuous_time():
            return TimeTriggeredPlan(res)
        else:
            return SequentialPlan([ai for _, ai, _ in res])

    @abstractmethod
    def encode_step_zero(self) -> Any | None:
        pass

    @abstractmethod
    def encode_step(self, step: int) -> tuple[Any, Any]:
        pass

    def _get_events(self) -> set[Event]:
        events: set[Event] = set()
        start_timing = StartTiming()
        global_end_timing = GlobalEndTiming()

        for act in self.actions:
            if isinstance(act, InstantaneousAction):
                events.add(
                    (
                        act,
                        start_timing,
                        frozenset(act.preconditions),
                        frozenset(act.effects),
                    )
                )
            else:
                assert isinstance(act, DurativeAction)
                for interval, cl in act.conditions.items():
                    conds = frozenset(cl)
                    effs: frozenset = frozenset()
                    if not interval.is_left_open():
                        events.add((act, interval.lower, conds, effs))
                    if not interval.is_right_open():
                        events.add((act, interval.upper, conds, effs))

                for timing, el in act.effects.items():
                    events.add((act, timing, frozenset(), frozenset(el)))

        for interval, cl in self.problem.timed_goals.items():
            conds = frozenset(cl)
            effs = frozenset()
            if not interval.is_left_open():
                events.add((None, interval.lower, conds, effs))
            if not interval.is_right_open():
                events.add((None, interval.upper, conds, effs))

        for timing, el in self.problem.timed_effects.items():
            events.add((None, timing, frozenset(), frozenset(el)))

        events.add(
            (None, global_end_timing, frozenset(self.problem.goals), frozenset())
        )

        return events

    def _get_mutex_couples(self) -> list[tuple]:
        mutex_couples: list[tuple] = []
        events = list(self._get_events())
        for i, event_a in enumerate(events):
            action_a, timing_a, cond_a, eff_a = event_a
            for event_b in events[i + 1 :]:
                action_b, timing_b, cond_b, eff_b = event_b
                if action_a == action_b and (action_a is None or timing_a == timing_b):
                    continue
                mutex_conds = self.is_mutex(cond_a, eff_a, cond_b, eff_b)
                if mutex_conds:
                    mutex_couples.append(
                        ((action_a, timing_a), (action_b, timing_b), mutex_conds)
                    )
            if action_a is not None:
                mutex_couples.append(((action_a, timing_a),))
        return mutex_couples

    def _get_touchers(
        self, problem: Problem
    ) -> dict[Fluent, dict[FNode, list[Toucher]]]:
        touchers: dict[Fluent, dict[FNode, list[Toucher]]] = {}
        for a in problem.actions:
            if isinstance(a, InstantaneousAction):
                for e in a.effects:
                    fluent_dict = touchers.setdefault(e.fluent.fluent(), {})
                    fluent_dict.setdefault(e.fluent, []).append((a, None, e))
            elif isinstance(a, DurativeAction):
                for t, le in a.effects.items():
                    for e in le:
                        fluent_dict = touchers.setdefault(e.fluent.fluent(), {})
                        fluent_dict.setdefault(e.fluent, []).append((a, t, e))
        for t, le in problem.timed_effects.items():
            for e in le:
                fluent_dict = touchers.setdefault(e.fluent.fluent(), {})
                fluent_dict.setdefault(e.fluent, []).append((None, t, e))
        return touchers

    def encode_mutex_constraints(self, i: int, j: int, h: int | None) -> SMTFNode:
        res = []

        def encode_timing(action: Action | None, timing: Timing, step: int) -> SMTFNode:
            if isinstance(action, InstantaneousAction):
                assert timing.is_from_start() and not timing.is_global()
                return self.t(step)
            elif isinstance(action, DurativeAction):
                assert not timing.is_global()
                return self.encode_tp(action, timing, step, h)
            else:
                # assert action is None and timing.is_global() -> It is commented due to a problem in the UnifiedPlanning test-cases, where some tils have StartTiming instead of GlobalStartTiming
                return self.encode_problem_tp(timing, h)

        for mutex_element in self._mutex_couples:
            if len(mutex_element) == 3:
                (action_a, timing_a), (action_b, timing_b), mutex_conds = mutex_element
            else:
                # Expand case where only 1 element is in the mutex couples
                # meaning the event must be in mutex with itself
                assert len(mutex_element) == 1
                ((action_a, timing_a),) = mutex_element
                ((action_b, timing_b),) = mutex_element
                mutex_conds = []

            def is_global_end(timing: Timing) -> bool:
                return timing.is_global() and timing.is_from_end()

            if (
                (i == j and action_a == action_b)
                or is_global_end(timing_a)
                or is_global_end(timing_b)
                or (i != j and timing_a == timing_b)
            ):
                continue
            time_of_a = encode_timing(action_a, timing_a, i)
            time_of_b = encode_timing(action_b, timing_b, j)
            if self.epsilon is None:
                same_timing = self.mgr.Equals(time_of_a, time_of_b)
            else:
                # If epsilon is defined, 2 mutex events don't have the same timing if their distance is > epsilon
                assert self.epsilon > 0
                eps = self.mgr.Real(self.epsilon)
                a_b = self.mgr.LT(self.mgr.Minus(time_of_a, time_of_b), eps)
                b_a = self.mgr.LT(self.mgr.Minus(time_of_b, time_of_a), eps)
                same_timing = self.mgr.And(a_b, b_a)

            mutex_cond_list = []
            for f1, f2 in mutex_conds:
                mutex_cond_list.append(
                    self.mgr.And(
                        [
                            self.mgr.EqualsOrIff(
                                self.to_smt(f1c, i, i, action_a),
                                self.to_smt(f2c, j, j, action_b),
                            )
                            for f1c, f2c in zip(f1.args, f2.args, strict=True)
                        ]
                    )
                )
            if len(mutex_cond_list) == 0:
                mutex_cond_list.append(self.mgr.TRUE())

            if action_a is None:
                assert action_b is not None
                # a is a tils, b is an action
                b_j = self.a(action_b, j)
                res.append(
                    self.mgr.Not(
                        self.mgr.And(b_j, same_timing, self.mgr.Or(mutex_cond_list))
                    )
                )
            else:
                a_i = self.a(action_a, i)
                if action_b is None:
                    # a is an action, b is a tils
                    res.append(
                        self.mgr.Not(
                            self.mgr.And(a_i, same_timing, self.mgr.Or(mutex_cond_list))
                        )
                    )
                else:
                    # both are actions
                    b_j = self.a(action_b, j)
                    res.append(
                        self.mgr.Not(
                            self.mgr.And(
                                a_i, b_j, same_timing, self.mgr.Or(mutex_cond_list)
                            )
                        )
                    )

        return self.mgr.And(res)

    def encode_increasing_time(self, i: int) -> SMTFNode:
        if i == 1:
            # First valid step must be >= 0
            return self.mgr.LE(self.mgr.Real(0), self.t(i))
        if self.epsilon is None:
            return self.mgr.LT(self.t(i - 1), self.t(i))
        assert self.epsilon > 0
        return self.mgr.LE(
            self.mgr.Plus(self.t(i - 1), self.mgr.Real(self.epsilon)), self.t(i)
        )

    @cache
    def _fluent_mod(self, fluent: Fluent, fluent_exp: FNode | None) -> SMTFNode:
        naming = fluent if fluent_exp is None else fluent_exp
        fluent_mod_var = self.mgr.FreshSymbol(template=f"mod_{naming}%d")
        self.fluent_mod_var[fluent_mod_var] = fluent, fluent_exp
        return fluent_mod_var

    @cache
    def fluent_mod(
        self, fluent_exp: FNode, a: Action | None, w: int | None
    ) -> SMTFNode:
        fluent_parameters = self._get_sorted_parameters(fluent_exp, a)
        if not self.ground_abstract_step:
            return self._fluent_mod(fluent_exp.fluent(), None)
        elif not fluent_parameters:
            return self._fluent_mod(fluent_exp.fluent(), fluent_exp)

        res = []
        assert a is not None and w is not None
        # relevant parameters are computed in order to eliminate randomness in the order
        # of the parameters given to the self._get_possible_parameters_assignments
        for parameters_value in self._get_possible_parameters_assignments(
            fluent_parameters
        ):
            sub_res = []
            assignments = dict(zip(fluent_parameters, parameters_value, strict=True))
            ground_fluent_exp = fluent_exp.substitute(
                cast(dict[Expression, Expression], assignments)
            )
            sub_res.append(
                self._fluent_mod(ground_fluent_exp.fluent(), ground_fluent_exp)
            )
            for param_exp, obj_exp in assignments.items():
                sub_res.append(
                    self.mgr.EqualsOrIff(
                        self.to_smt(param_exp, w, w, scope=a), self.to_smt(obj_exp, w)
                    )
                )
            res.append(self.mgr.And(sub_res))
        return self.mgr.Or(res)

    @cache
    def _get_possible_parameters_assignments(
        self, parameters: tuple[FNode, ...]
    ) -> tuple[tuple[FNode, ...], ...]:
        # Generates all the possible assignments that the given parameters have in the given problem
        types = tuple(param.type for param in parameters)
        domain_sizes = tuple(domain_size(self.problem, t) for t in types)
        items_list: list[list[FNode]] = []
        for size, type in zip(domain_sizes, types, strict=True):
            items_list.append([domain_item(self.problem, type, j) for j in range(size)])
        return tuple(product(*items_list))

    def encode_abstract_instantaneous_action(
        self, action: InstantaneousAction, h: int
    ) -> SMTFNode:
        assert self.optimal
        terms = []
        a_h = self.a(action, h)

        # Encode preconditions
        for p in action.preconditions:
            condition_last_concrete_step = self.to_smt(p, h - 1, h, scope=action)

            condition_abstract_step = self.mgr.Or(
                self.fluent_mod(exp, action, h) for exp in self._get_sorted_free_vars(p)
            )
            terms.append(
                self.mgr.Or(condition_last_concrete_step, condition_abstract_step)
            )
        return self.mgr.Implies(a_h, self.mgr.And(terms))

    def phi_sched(self, h: int) -> SMTFNode:
        # This method handles conditions that are in the abstract step. Those conditions
        # either need to be True in the step h-1 OR an effect touching the condition must
        # be scheduled before the condition time
        res = []

        # Handles timed_goals that are scheduled after t(h-1)
        for interval, goals in self.problem.timed_goals.items():
            timing = interval.lower
            interval_in_abstract_step = self.mgr.GT(
                self.encode_problem_tp(timing, h), self.t(h - 1)
            )
            empty_interval_operand = self.mgr.LE
            if interval.is_left_open() or interval.is_right_open():
                empty_interval_operand = self.mgr.LT
            interval_not_empty = empty_interval_operand(
                self.encode_problem_tp(interval.lower, h),
                self.encode_problem_tp(interval.upper, h),
            )
            for goal in goals:
                goal_not_satisfied = self.mgr.Not(self.to_smt(goal, h - 1))
                res.append(
                    self.mgr.Implies(
                        self.mgr.And(
                            goal_not_satisfied,
                            interval_in_abstract_step,
                            interval_not_empty,
                        ),
                        self._phi_sched_parametrized_formula(
                            goal, timing, interval.is_left_open(), None, None, h
                        ),
                    )
                )

        # Handles Durative Actions that started in a concrete step but still have to end
        # in the abstract step
        for a in self.actions:
            if not isinstance(a, DurativeAction):
                continue
            for s in range(1, h):
                sub_res = []
                for interval, cl in a.conditions.items():
                    timing = interval.lower
                    if interval.is_left_open():
                        interval_in_abstract_step = self.mgr.GE(
                            self.encode_tp(a, timing, s, h), self.t(h - 1)
                        )
                    else:
                        interval_in_abstract_step = self.mgr.GT(
                            self.encode_tp(a, timing, s, h), self.t(h - 1)
                        )
                    empty_interval_operand = self.mgr.LE
                    if interval.is_left_open() or interval.is_right_open():
                        empty_interval_operand = self.mgr.LT
                    interval_not_empty = empty_interval_operand(
                        self.encode_tp(a, interval.lower, s, h),
                        self.encode_tp(a, interval.upper, s, h),
                    )
                    for cond in cl:
                        cond_not_satisfied = self.mgr.Not(
                            self.to_smt(cond, h - 1, s, scope=a)
                        )
                        sub_res.append(
                            self.mgr.Implies(
                                self.mgr.And(
                                    cond_not_satisfied,
                                    interval_in_abstract_step,
                                    interval_not_empty,
                                ),
                                self._phi_sched_parametrized_formula(
                                    cond, timing, interval.is_left_open(), a, s, h
                                ),
                            )
                        )
                res.append(self.mgr.Implies(self.a(a, s), self.mgr.And(sub_res)))

        # Handles all the actions in the abstract step
        for a in self.abstract_step_actions:
            assert self.epsilon is not None and self.epsilon > 0
            sub_res = []
            sub_res.append(
                self.mgr.LE(
                    self.mgr.Plus(self.t(h - 1), self.mgr.Real(self.epsilon)),
                    self.t_a(a, h),
                )
            )
            if isinstance(a, InstantaneousAction):
                for cond in a.preconditions:
                    cond_not_satisfied = self.mgr.Not(self.to_smt(cond, h - 1, h, a))
                    sub_res.append(
                        self.mgr.Implies(
                            cond_not_satisfied,
                            self._phi_sched_parametrized_formula(
                                cond, None, False, a, h, h
                            ),
                        )
                    )
            else:
                assert isinstance(a, DurativeAction)
                for interval, cl in a.conditions.items():
                    timing = interval.lower
                    empty_interval_operand = self.mgr.LE
                    if interval.is_left_open() or interval.is_right_open():
                        empty_interval_operand = self.mgr.LT
                    interval_not_empty = empty_interval_operand(
                        self.encode_tp(a, interval.lower, h, h),
                        self.encode_tp(a, interval.upper, h, h),
                    )
                    for cond in cl:
                        cond_not_satisfied = self.mgr.Not(
                            self.to_smt(cond, h - 1, h, a)
                        )
                        sub_res.append(
                            self.mgr.Implies(
                                self.mgr.And(cond_not_satisfied, interval_not_empty),
                                self._phi_sched_parametrized_formula(
                                    cond, timing, interval.is_left_open(), a, h, h
                                ),
                            )
                        )
            res.append(self.mgr.Implies(self.a(a, h), self.mgr.And(sub_res)))

        return self.mgr.And(res)

    def encode_density_constraint(self, i: int) -> SMTFNode:
        t_i = self.t(i)

        sub_res = [
            self.mgr.Equals(self.encode_problem_tp(t, i), t_i)
            for t in self.problem.timed_effects
        ]

        for act in self.actions:
            sub_res.append(self.a(act, i))
            if isinstance(act, DurativeAction):
                for s in range(1, i):
                    a_s = self.a(act, s)
                    for t in act.effects:
                        effect_at_t_i = self.mgr.Equals(
                            self.encode_tp(act, t, s, i), t_i
                        )
                        sub_res.append(self.mgr.And(a_s, effect_at_t_i))

        return self.mgr.Or(sub_res)

    def uses_abstact_step(self, i: int, h: int | None) -> SMTFNode:
        last_concrete_step_time = self.t(i)
        res = [self.to_smt(g, i) for g in self.problem.goals]

        res.extend(
            self.mgr.LE(self.encode_problem_tp(it.upper, h), self.t(i))
            for it in self.problem.timed_goals
        )

        res.extend(
            self.mgr.LE(self.encode_problem_tp(t, h), last_concrete_step_time)
            for t in self.problem.timed_effects
        )

        for act in self.actions:
            if isinstance(act, DurativeAction):
                for j in range(1, i + 1):
                    a_j = self.a(act, j)
                    end_a_j = self.mgr.Plus(self.t(j), self.dur(act, j))
                    ends_before_abstract = self.mgr.LE(end_a_j, last_concrete_step_time)
                    res.append(self.mgr.Implies(a_j, ends_before_abstract))

        return self.mgr.Not(self.mgr.And(res))

    def _phi_sched_parametrized_formula(
        self,
        phi: FNode,
        t: Timing | None,
        left_open: bool,
        a: Action | None,
        w: int | None,
        h: int,
    ) -> SMTFNode:
        res = []
        if a is None:
            assert w is None and t is not None
            phi_time = self.encode_problem_tp(t, h)
        elif t is None:
            assert isinstance(a, InstantaneousAction) and w is not None
            phi_time = self.t_a(a, h)
        else:
            assert isinstance(a, DurativeAction) and w is not None
            phi_time = self.encode_tp(a, t, w, h)

        for fluent_exp in self._get_sorted_free_vars(phi):
            fluent_params = self._get_sorted_parameters(fluent_exp, a)
            if not fluent_params or not self.ground_abstract_step:
                res.append(
                    self.mgr.And(
                        self.fluent_mod(fluent_exp, a, w),
                        self._phi_sched_formula(phi_time, fluent_exp, left_open, h),
                    )
                )
            else:
                assert w is not None and w < h, (
                    "parameters should come only from actions started in concrete steps"
                )
                for parameter_assignment in self._get_possible_parameters_assignments(
                    fluent_params
                ):
                    assignments = dict(
                        zip(fluent_params, parameter_assignment, strict=True)
                    )
                    p_eq = []
                    for param_exp, obj_exp in assignments.items():
                        p_eq.append(
                            self.mgr.EqualsOrIff(
                                self.to_smt(param_exp, w, w, scope=a),
                                self.to_smt(obj_exp, w),
                            )
                        )
                    parameters_equality = self.mgr.And(p_eq)
                    ground_fluent_exp = fluent_exp.substitute(
                        cast(dict[Expression, Expression], assignments)
                    )
                    res.append(
                        self.mgr.And(
                            parameters_equality,
                            self.fluent_mod(ground_fluent_exp, a, w),
                            self._phi_sched_formula(
                                phi_time, ground_fluent_exp, left_open, h
                            ),
                        )
                    )

        return self.mgr.Or(res)

    def _phi_sched_formula(
        self, phi_time: SMTFNode, fluent_exp: FNode, left_open: bool, h: int
    ) -> SMTFNode:
        res = []
        last_t = self.t(h - 1)
        if self.ground_abstract_step:
            abstract_touchers_dict = self.abstract_step_touchers.get(
                fluent_exp.fluent(), {}
            )
            abstract_touchers: Iterable[Toucher] = abstract_touchers_dict.get(
                fluent_exp, []
            )
        else:
            abstract_touchers_dict = self.abstract_step_touchers.get(
                fluent_exp.fluent(), {}
            )
            abstract_touchers = chain(*abstract_touchers_dict.values())

        for b, t, _e in abstract_touchers:
            assert self.epsilon is not None
            if isinstance(b, DurativeAction):
                # if the action is durative, it might have started in the concrete steps and still
                # be relevant in the abstract steps (for example it still has to end)
                # TODO possible improvements?
                assert t is not None  # durative-action effect timings are set
                parameters_assignment = {}
                lifted_a = b
                if self.ground_abstract_step:
                    lifted_ai = self.map_back_action_instance(b())
                    lifted_a, params_a = lifted_ai.action, lifted_ai.actual_parameters
                    parameters_assignment = dict(
                        zip(
                            map(self.em.ParameterExp, lifted_a.parameters),
                            params_a,
                            strict=True,
                        )
                    )
                for k in range(1, h):
                    b_k_formula = [self.a(lifted_a, k)]
                    if self.ground_abstract_step:
                        parameters_equality = []
                        for param_exp, obj_exp in parameters_assignment.items():
                            parameters_equality.append(
                                self.mgr.EqualsOrIff(
                                    self.to_smt(param_exp, k, k, scope=lifted_a),
                                    self.to_smt(obj_exp, k),
                                )
                            )
                        b_k_formula.append(self.mgr.And(parameters_equality))
                    e_k_time = self.encode_tp(lifted_a, t, k, h)
                    b_k_formula.append(
                        self.mgr.LE(
                            self.mgr.Plus(last_t, self.mgr.Real(self.epsilon)), e_k_time
                        )
                    )
                    if left_open:
                        b_k_formula.append(self.mgr.LE(e_k_time, phi_time))
                    else:
                        b_k_formula.append(
                            self.mgr.LE(
                                self.mgr.Plus(e_k_time, self.mgr.Real(self.epsilon)),
                                phi_time,
                            )
                        )
                    res.append(self.mgr.And(b_k_formula))

            h_step_formula = []
            if b is not None:  # Instantaneous or Durative action
                h_step_formula = [self.a(b, h)]
                e_h_time = self.t_a(b, h) if t is None else self.encode_tp(b, t, h, h)
            else:  # timed effect
                assert t is not None
                e_h_time = self.encode_problem_tp(t, h)
            h_step_formula.append(
                self.mgr.LE(
                    self.mgr.Plus(last_t, self.mgr.Real(self.epsilon)), e_h_time
                )
            )
            if left_open:
                h_step_formula.append(self.mgr.LE(e_h_time, phi_time))
            else:
                h_step_formula.append(
                    self.mgr.LE(
                        self.mgr.Plus(e_h_time, self.mgr.Real(self.epsilon)), phi_time
                    )
                )
            res.append(self.mgr.And(h_step_formula))
        return self.mgr.Or(res)

    def _get_sorted_parameters(
        self, exp: FNode, action: Action | None
    ) -> tuple[FNode, ...]:
        params = self.param_getter.get(exp)
        if action is None:
            assert not params
            return ()
        param_exps = map(self.em.ParameterExp, action.parameters)
        return tuple(filter(lambda x: x in params, param_exps))

    def _get_sorted_free_vars(self, exp: FNode) -> tuple[FNode, ...]:
        fve = self.problem.environment.free_vars_extractor
        fluents = fve.get(exp)
        return tuple(sorted(fluents, key=str))

    def objective_to_minimize(
        self, i: int, h: int | None
    ) -> tuple[list[Any], list[SMTFNode] | None]:
        assert len(self.problem.quality_metrics) < 2, (
            "Problem has more than one quality metric"
        )
        metric = (
            self.problem.quality_metrics[0] if self.problem.quality_metrics else None
        )
        if metric is None or metric.is_minimize_makespan():
            makespan = self.mgr.FreshSymbol(pysmt.typing.REAL, "makespan%d")
            terms = [self.mgr.GE(makespan, self.t(i))]
            for act in self.actions:
                if isinstance(act, DurativeAction):
                    terms.extend(
                        self.mgr.GE(
                            makespan, self.mgr.Plus(self.t(j), self.dur(act, j))
                        )
                        for j in range(1, i + 1)
                    )
            timed_goals_timings = chain(
                *((x.lower, x.upper) for x in self.problem.timed_goals)
            )
            problem_timings = chain(
                timed_goals_timings, self.problem.timed_effects.keys()
            )
            for timing in filter(lambda x: x.is_from_start(), problem_timings):
                assert isinstance(timing, Timing)
                terms.append(self.mgr.GE(makespan, self.encode_problem_tp(timing, h)))
            for a in self.abstract_step_actions:
                t_a = self.t_a(a, i + 1)
                if isinstance(a, InstantaneousAction):
                    terms.append(self.mgr.GE(makespan, t_a))
                else:
                    terms.append(
                        self.mgr.GE(makespan, self.mgr.Plus(t_a, self.dur(a, i + 1)))
                    )
            if self.secondary_objective is None:
                return [MinimizationGoal(makespan)], terms
            elif self.secondary_objective == "weighted":
                return [
                    MinimizationGoal(
                        self.mgr.Ite(
                            self.uses_abstact_step(i, h),
                            self.mgr.Plus(
                                makespan,
                                self.mgr.Real((1, 1000))
                                if self.epsilon is None
                                else self.mgr.Real(self.epsilon / 2),
                            ),
                            makespan,
                        )
                    )
                ], terms
            elif self.secondary_objective == "lexicographic":
                return [
                    MinimizationGoal(makespan),
                    MinimizationGoal(
                        self.mgr.Ite(
                            self.uses_abstact_step(i, h),
                            self.mgr.Real(1),
                            self.mgr.Real(0),
                        )
                    ),
                ], terms
            else:
                raise ValueError(
                    f"Secondary objective {self.secondary_objective} unknown"
                )
        elif isinstance(metric, MinimizeActionCosts):
            max_smt_goal, min_goal = self._get_max_smt_and_minimization_goal(
                metric, i + 1
            )
            objs: list[MaxSMTGoal | MinimizationGoal]
            if self.secondary_objective is None:
                objs = [max_smt_goal]
            elif self.secondary_objective == "weighted":
                max_smt_goal.add_soft_clause(
                    self.mgr.Not(self.uses_abstact_step(i, h)), 0.001
                )
                objs = [max_smt_goal]
            elif self.secondary_objective == "lexicographic":
                objs = [
                    min_goal,
                    MinimizationGoal(
                        self.mgr.Ite(
                            self.uses_abstact_step(i, h),
                            self.mgr.Real(1),
                            self.mgr.Real(0),
                        )
                    ),
                ]
            else:
                raise ValueError(
                    f"Secondary objective {self.secondary_objective} unknown"
                )
            return objs, None
        else:
            raise NotImplementedError(f"Metric {metric} not supported")

    def _get_max_smt_and_minimization_goal(
        self, metric: MinimizeActionCosts, h: int
    ) -> tuple[MaxSMTGoal, MinimizationGoal]:
        max_smt_goal = MaxSMTGoal()
        costs = []
        range_lim = h if self.ground_abstract_step else h + 1
        for a in self.actions:
            for assignments, cost in self._get_action_costs(metric, a):
                weight = cost.constant_value()
                for i in range(range_lim):
                    clauses = [self.a(a, i)]
                    for param_exp, obj_exp in assignments.items():
                        assert param_exp.is_parameter_exp()
                        clauses.append(
                            self.mgr.EqualsOrIff(
                                self.to_smt(param_exp, i, scope=a),
                                self.to_smt(obj_exp, i),
                            )
                        )
                    costs.append(
                        self.mgr.Ite(
                            self.mgr.And(clauses),
                            self.mgr.Real(weight),
                            self.mgr.Real(0),
                        )
                    )
                    max_smt_goal.add_soft_clause(
                        self.mgr.Not(self.mgr.And(clauses)), weight
                    )

        # The cost of the action in the abstract step must be added
        if self.ground_abstract_step:
            grounded_metric = self.abstract_step_metrics[0]
            assert isinstance(grounded_metric, MinimizeActionCosts)
            for a in self.abstract_step_actions:
                action_cost = grounded_metric.get_action_cost(a)
                assert action_cost is not None
                cost = self.simplifier.simplify(action_cost)
                weight = cost.constant_value()
                costs.append(
                    self.mgr.Ite(self.a(a, h), self.mgr.Real(weight), self.mgr.Real(0))
                )
                max_smt_goal.add_soft_clause(self.mgr.Not(self.a(a, h)), weight)
        return max_smt_goal, MinimizationGoal(self.mgr.Plus(costs))

    @cache
    def _get_action_costs(
        self, metric: MinimizeActionCosts, action: Action
    ) -> list[tuple[dict[FNode, FNode], FNode]]:
        # This method takes the metric and the action and returns a list
        # containing  Tuples, each Tuple contains 2 element, the first one is
        # a Dictionary that contains as keys the action parameters and
        # as values the object used to ground the action and generate a constant cost
        #
        # One important note is that this method does not generate every possible grounding of
        # the action, but only grounds the parameters that are actually involved in the cost
        assert isinstance(metric, MinimizeActionCosts)
        action_cost = metric.get_action_cost(action)
        assert action_cost is not None
        cost = self.simplifier.simplify(action_cost)
        if cost.is_constant():  # cost does not depend on parameters
            return [({}, cost)]
        res = []
        cost_parameters = self._get_sorted_parameters(cost, action)
        for parameters_value in self._get_possible_parameters_assignments(
            cost_parameters
        ):
            assignments = dict(zip(cost_parameters, parameters_value, strict=True))
            grounded_cost = self.simplifier.simplify(
                cost.substitute(cast(dict[Expression, Expression], assignments))
            )
            assert grounded_cost.is_constant(), (
                f"Non constant expression detected in ActionCosts: {action.name}, {metric.get_action_cost(action)}"
            )
            res.append((assignments, grounded_cost))
        return res
