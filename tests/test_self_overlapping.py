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

import os
import sys
from itertools import combinations
from typing import Any

import pytest
from unified_planning.engines import PlanGenerationResultStatus
from unified_planning.shortcuts import OneshotPlanner

sys.path.insert(
    0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "benchmarks"))
)

from test_cases.self_overlapping import get_problem

ENGINES: list[tuple[str, dict[str, Any]]] = [
    ("tempest", {"incremental": True, "solver_name": "z3"}),
    ("tempest", {"incremental": False, "solver_name": "z3"}),
    ("tempest-opt", {"incremental": True, "solver_name": "z3"}),
    ("tempest-opt", {"incremental": False, "solver_name": "z3"}),
]


@pytest.mark.parametrize(("name", "params"), ENGINES)
def test_plan_needs_overlapping_instances(name: str, params: dict[str, Any]) -> None:
    problem = get_problem(nCounterElements=1, goal_value=2, goal_time=5.1)
    with OneshotPlanner(name=name, params=params) as planner:
        res = planner.solve(problem)
    assert res.status in (
        PlanGenerationResultStatus.SOLVED_SATISFICING,
        PlanGenerationResultStatus.SOLVED_OPTIMALLY,
    )
    assert res.plan is not None
    # Satisficing engines may add actions ending after the deadline, so look for one overlapping pair.
    assert any(
        str(aa) == str(ab) and sa < sb + db and sb < sa + da
        for (sa, aa, da), (sb, ab, db) in combinations(res.plan.timed_actions, 2)
    )


@pytest.mark.parametrize(("name", "params"), ENGINES[:2])
def test_same_problem_unsolvable_without_overlap(
    name: str, params: dict[str, Any]
) -> None:
    problem = get_problem(nCounterElements=1, goal_value=2, goal_time=5.1)
    problem.self_overlapping = False
    with OneshotPlanner(name=name, params={**params, "horizon": 6}) as planner:
        res = planner.solve(problem)
    assert res.plan is None
