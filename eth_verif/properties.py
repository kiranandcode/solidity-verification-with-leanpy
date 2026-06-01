"""Property generators and registry for game-theoretic verification.

Each generator takes an ExtractedGame and annotation arguments, and returns
a Property (list of proof obligations) that can be discharged by the Lean kernel.

When ``game.func_repr_lean`` is available, generates ``deriveGame``-based goals
that let Lean derive the game from the FuncRepr and verify predicates directly.
Otherwise, falls back to arithmetic goals built from the payoff matrix.
"""

from __future__ import annotations

import itertools
import re
from typing import TYPE_CHECKING, Callable

from eth_verif.lean_bridge import Obligation, Property
from eth_verif.payoff_matrix import ExtractedConstraints, ExtractedGame

if TYPE_CHECKING:
    from eth_verif.annotations import CheckAnnotation, PropertyAnnotation


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _lean_expr(py_expr: str) -> str:
    return py_expr.strip()


def quantified_goal(game: ExtractedGame, prop: str) -> str:
    """Wrap a proposition in forall params, constraints, assumptions -> prop."""
    all_params = game.params + game.continuous_params
    params = " ".join(all_params)
    all_hyps = game.constraints + game.continuous_constraints + game.assumptions
    hyps = [_lean_prop(c) for c in all_hyps]
    return f"∀ ({params} : ℚ), " + " → ".join(hyps + [prop])


def intro_all(game: ExtractedGame) -> str:
    """Introduce all params, constraint hypotheses, and assumption hypotheses."""
    all_params = game.params + game.continuous_params
    params = " ".join(all_params)
    all_hyps = game.constraints + game.continuous_constraints + game.assumptions
    hyps = " ".join(f"h{i}" for i in range(len(all_hyps)))
    return f"intro {params} {hyps}"


def _pay(game: ExtractedGame, profile: tuple[str, ...], player: int) -> str:
    """Look up a payoff expression from the matrix."""
    return _lean_expr(game.payoffs[profile][player])


def _all_profiles(game: ExtractedGame) -> list[tuple[str, ...]]:
    """All strategy profiles (Cartesian product of strategies for each player)."""
    return list(itertools.product(game.strategies, repeat=len(game.players)))


def _opponent_profiles(game: ExtractedGame, player_idx: int) -> list[tuple[str, ...]]:
    """All strategy combinations for opponents (all players except player_idx)."""
    n = len(game.players)
    if n == 1:
        return [()]
    return list(itertools.product(game.strategies, repeat=n - 1))


def _insert_strategy(
    opp_profile: tuple[str, ...], player_idx: int, strategy: str
) -> tuple[str, ...]:
    """Build a full profile by inserting player's strategy at player_idx."""
    return opp_profile[:player_idx] + (strategy,) + opp_profile[player_idx:]


def _strat_to_bool(game: ExtractedGame, strategy: str) -> str:
    """Convert a strategy name to its Lean Bool literal.

    strategy_map gives the action-variable value (True = defected).
    purePayoff/mkTwoByTwo use True = Cooperate, so we negate.
    """
    if strategy not in game.strategy_map:
        raise ValueError(
            f"Unknown strategy '{strategy}' — "
            f"available: {', '.join(sorted(game.strategy_map))}"
        )
    return "false" if game.strategy_map[strategy] else "true"


# ---------------------------------------------------------------------------
# deriveGame-based tactic helpers
# ---------------------------------------------------------------------------

# Simp lemmas for reducing purePayoff on mkTwoByTwo to scalar ℚ values
_PAYOFF_LEMMAS = (
    "purePayoff_ff_0, purePayoff_ff_1, purePayoff_ft_0, purePayoff_ft_1, "
    "purePayoff_tf_0, purePayoff_tf_1, purePayoff_tt_0, purePayoff_tt_1"
)


def _derive_game_goal(game: ExtractedGame, predicate: str) -> str:
    """Build: ∀ (params : ℚ), constraints → predicate (deriveGame func [params]) ..."""
    params = " ".join(game.params)
    hyps = [_lean_prop(c) for c in game.constraints]
    prop = f"{predicate}"
    return f"∀ ({params} : ℚ), " + " → ".join(hyps + [prop])


def _derive_game_term(game: ExtractedGame) -> str:
    """Build: deriveGame (<funcRepr>) [p1, p2, ...]"""
    param_list = ", ".join(game.params)
    return f"deriveGame ({game.func_repr_lean}) [{param_list}]"


def _coop_defect_strats(game: ExtractedGame) -> tuple[str, str]:
    """Return (cooperate_strategy, defect_strategy) based on strategy_map.

    The strategy with strategy_map=False (action=not defected) is 'cooperate' (true).
    """
    coop = defect = game.strategies[0]
    for s in game.strategies:
        if game.strategy_map.get(s, False):
            defect = s
        else:
            coop = s
    return coop, defect


def _mkTwoByTwo_term(game: ExtractedGame) -> str:
    """Build: mkTwoByTwo (cc) (cd) (dc) (dd) from the payoff matrix.

    cc (true,true) = cooperate,cooperate payoffs
    cd (true,false) = P1 cooperates, P2 defects
    dc (false,true) = P1 defects, P2 cooperates
    dd (false,false) = both defect

    When payoff_expr_trees is available, uses PayoffExprData to generate
    Lean ℚ expressions with correct parenthesization matching evalPayoff.
    """
    from eth_verif.cond_expr import payoff_expr_to_lean_q

    coop, defect = _coop_defect_strats(game)
    n = len(game.players)

    def pair(profile: tuple[str, ...]) -> str:
        if game.payoff_expr_trees and profile in game.payoff_expr_trees:
            exprs = game.payoff_expr_trees[profile]
            return ", ".join(
                payoff_expr_to_lean_q(exprs[i], game.params) for i in range(n)
            )
        return ", ".join(_lean_expr(game.payoffs[profile][i]) for i in range(n))

    cc = f"({pair((coop, coop))})"
    cd = f"({pair((coop, defect))})"
    dc = f"({pair((defect, coop))})"
    dd = f"({pair((defect, defect))})"
    return f"mkTwoByTwo {cc} {cd} {dc} {dd}"


# ---------------------------------------------------------------------------
# deriveGame-based property generators
# ---------------------------------------------------------------------------


def _dg_strict_dominance(
    game: ExtractedGame, dominant_strategy: str, player: str
) -> Property:
    """Strict dominance via deriveGame."""
    player_idx = game.players.index(player)
    s_bool = _strat_to_bool(game, dominant_strategy)
    g = _derive_game_term(game)
    m = _mkTwoByTwo_term(game)
    pred_name = "strictDomP1" if player_idx == 0 else "strictDomP2"
    pred = f"CoopDefectGame.{pred_name} ({g}) {s_bool}"
    goal = _derive_game_goal(game, pred)
    intro = intro_all(game)
    tactic = (
        f"{intro}; "
        f"change CoopDefectGame.{pred_name} ({m}) {s_bool}; "
        f"simp only [CoopDefectGame.{pred_name}, Bool.not_true, Bool.not_false, {_PAYOFF_LEMMAS}]; "
        f"constructor <;> linarith"
    )
    return Property(
        f"strict_dom_{player}",
        f"{dominant_strategy.title()} strictly dominates for {player.title()}",
        [Obligation(f"strict_dom_{player}", goal, tactic)],
    )


def _dg_nash_equilibrium(game: ExtractedGame, *profile: str) -> Property:
    """Nash equilibrium via deriveGame."""
    bools = [_strat_to_bool(game, s) for s in profile]
    g = _derive_game_term(game)
    m = _mkTwoByTwo_term(game)
    pred = f"CoopDefectGame.isNashAt ({g}) {bools[0]} {bools[1]}"
    goal = _derive_game_goal(game, pred)
    intro = intro_all(game)
    tactic = (
        f"{intro}; "
        f"change CoopDefectGame.isNashAt ({m}) {bools[0]} {bools[1]}; "
        f"simp only [CoopDefectGame.isNashAt, Bool.not_true, Bool.not_false, {_PAYOFF_LEMMAS}]; "
        f"constructor <;> linarith"
    )
    return Property(
        f"nash_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is a Nash equilibrium",
        [Obligation(f"nash_{'_'.join(profile)}", goal, tactic)],
    )


def _dg_pareto_optimal(game: ExtractedGame, *profile: str) -> Property:
    """Pareto optimality via deriveGame."""
    bools = [_strat_to_bool(game, s) for s in profile]
    g = _derive_game_term(game)
    m = _mkTwoByTwo_term(game)
    pred = f"CoopDefectGame.paretoAt ({g}) {bools[0]} {bools[1]}"
    goal = _derive_game_goal(game, pred)
    intro = intro_all(game)
    tactic = (
        f"{intro}; "
        f"change CoopDefectGame.paretoAt ({m}) {bools[0]} {bools[1]}; "
        f"simp only [CoopDefectGame.paretoAt, {_PAYOFF_LEMMAS}]; "
        f"intro a1 a2; cases a1 <;> cases a2 <;> "
        f"simp only [{_PAYOFF_LEMMAS}] <;> "
        f"intro ⟨_, _, h⟩ <;> rcases h with h | h <;> linarith"
    )
    return Property(
        f"pareto_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is Pareto-optimal",
        [Obligation(f"pareto_{'_'.join(profile)}", goal, tactic)],
    )


def _dg_not_pareto_optimal(game: ExtractedGame, *profile: str) -> Property:
    """NOT Pareto-optimal via deriveGame, trying all candidate witnesses."""
    bools = [_strat_to_bool(game, s) for s in profile]
    g = _derive_game_term(game)
    m = _mkTwoByTwo_term(game)
    pred = f"CoopDefectGame.notParetoAt ({g}) {bools[0]} {bools[1]}"
    goal = _derive_game_goal(game, pred)
    intro = intro_all(game)

    # Try every non-self profile as a witness; Lean's `first` picks the valid one.
    # This avoids fragile string comparison of payoff expressions.
    witness_branches: list[str] = []
    for candidate in _all_profiles(game):
        if candidate == profile:
            continue
        wb = tuple(_strat_to_bool(game, s) for s in candidate)
        witness_branches.append(
            f"(refine ⟨{wb[0]}, {wb[1]}, ?_, ?_, ?_⟩ <;> "
            f"simp only [{_PAYOFF_LEMMAS}] <;> "
            f"first | linarith | exact Or.inl (by linarith) | exact Or.inr (by linarith))"
        )

    tactic = (
        f"{intro}; "
        f"change CoopDefectGame.notParetoAt ({m}) {bools[0]} {bools[1]}; "
        f"simp only [CoopDefectGame.notParetoAt, {_PAYOFF_LEMMAS}]; "
        f"first | {' | '.join(witness_branches)}"
    )
    return Property(
        f"not_pareto_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is NOT Pareto-optimal",
        [Obligation(f"not_pareto_{'_'.join(profile)}", goal, tactic)],
    )


def _dg_max_welfare(game: ExtractedGame, *profile: str) -> Property:
    """Max welfare via deriveGame."""
    bools = [_strat_to_bool(game, s) for s in profile]
    g = _derive_game_term(game)
    m = _mkTwoByTwo_term(game)
    pred = f"CoopDefectGame.maxWelfareAt ({g}) {bools[0]} {bools[1]}"
    goal = _derive_game_goal(game, pred)
    intro = intro_all(game)
    tactic = (
        f"{intro}; "
        f"change CoopDefectGame.maxWelfareAt ({m}) {bools[0]} {bools[1]}; "
        f"simp only [CoopDefectGame.maxWelfareAt, {_PAYOFF_LEMMAS}]; "
        f"intro a1 a2; cases a1 <;> cases a2 <;> "
        f"simp only [{_PAYOFF_LEMMAS}] <;> linarith"
    )
    return Property(
        f"welfare_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) maximizes social welfare",
        [Obligation(f"welfare_{'_'.join(profile)}", goal, tactic)],
    )


# ---------------------------------------------------------------------------
# Fallback arithmetic property generators (from payoff matrix)
# ---------------------------------------------------------------------------


def strict_dominance(
    game: ExtractedGame, dominant_strategy: str, player: str
) -> Property:
    """``dominant_strategy`` strictly dominates all other strategies for ``player``."""
    player_idx = game.players.index(player)
    alt_strategies = [s for s in game.strategies if s != dominant_strategy]
    intro = intro_all(game)

    obs: list[Obligation] = []
    for alt in alt_strategies:
        for oi, opp in enumerate(_opponent_profiles(game, player_idx)):
            dom_profile = _insert_strategy(opp, player_idx, dominant_strategy)
            alt_profile = _insert_strategy(opp, player_idx, alt)
            c_pay = _pay(game, dom_profile, player_idx)
            d_pay = _pay(game, alt_profile, player_idx)
            obs.append(
                Obligation(
                    f"dom_{player}_{alt}_{oi}",
                    quantified_goal(game, f"{c_pay} > {d_pay}"),
                    f"{intro}; linarith",
                )
            )

    return Property(
        f"strict_dom_{player}",
        f"{dominant_strategy.title()} strictly dominates for {player.title()}",
        obs,
    )


def nash_equilibrium(game: ExtractedGame, *profile: str) -> Property:
    """``profile`` is a Nash equilibrium (no player benefits from unilateral deviation)."""
    intro = intro_all(game)

    obs: list[Obligation] = []
    for pi, pname in enumerate(game.players):
        eq_pay = _pay(game, profile, pi)
        for alt in game.strategies:
            if alt == profile[pi]:
                continue
            deviated = profile[:pi] + (alt,) + profile[pi + 1 :]
            dev_pay = _pay(game, deviated, pi)
            obs.append(
                Obligation(
                    f"nash_{pname}_vs_{alt}",
                    quantified_goal(game, f"{eq_pay} ≥ {dev_pay}"),
                    f"{intro}; linarith",
                )
            )

    return Property(
        f"nash_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is a Nash equilibrium",
        obs,
    )


def pareto_optimal(game: ExtractedGame, *profile: str) -> Property:
    """``profile`` is Pareto-optimal (no outcome makes someone better off without hurting another)."""
    intro = intro_all(game)
    n = len(game.players)

    obs: list[Obligation] = []
    for alt in _all_profiles(game):
        if alt == profile:
            continue

        # Build: ¬(∧_i alt[i] >= ref[i]  ∧  (∨_i alt[i] > ref[i]))
        ge_parts = []
        gt_parts = []
        for i in range(n):
            ref_i = _pay(game, profile, i)
            alt_i = _pay(game, alt, i)
            ge_parts.append(f"{alt_i} ≥ {ref_i}")
            gt_parts.append(f"{alt_i} > {ref_i}")

        ge_conj = " ∧ ".join(ge_parts)
        gt_disj = " ∨ ".join(gt_parts)
        prop = f"¬({ge_conj} ∧ ({gt_disj}))"

        # Tactic: intro conjunction, rcases the disjunction, linarith each branch
        hyp_names = [f"h{chr(ord('a') + i)}" for i in range(n)]
        intro_conj = ", ".join(hyp_names + ["hstrict"])
        rcases_branches = " | ".join("hc" for _ in range(n))
        tactic = (
            f"{intro}; intro ⟨{intro_conj}⟩; "
            f"rcases hstrict with {rcases_branches} <;> linarith"
        )

        label = "_".join(alt)
        obs.append(
            Obligation(f"pareto_vs_{label}", quantified_goal(game, prop), tactic)
        )

    return Property(
        f"pareto_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is Pareto-optimal",
        obs,
    )


def not_pareto_optimal(game: ExtractedGame, *profile: str) -> Property:
    """``profile`` is NOT Pareto-optimal, witnessed by some dominating outcome.

    Builds a disjunctive goal over all candidate witnesses so the proof
    does not depend on fragile string comparison of payoff expressions.
    """
    intro = intro_all(game)
    n = len(game.players)

    candidates = [c for c in _all_profiles(game) if c != profile]

    # Build one Pareto-dominance clause per candidate witness
    clauses: list[str] = []
    for candidate in candidates:
        ge_parts = []
        gt_parts = []
        for i in range(n):
            ref_i = _pay(game, profile, i)
            wit_i = _pay(game, candidate, i)
            ge_parts.append(f"{wit_i} ≥ {ref_i}")
            gt_parts.append(f"{wit_i} > {ref_i}")
        ge_conj = " ∧ ".join(ge_parts)
        gt_disj = " ∨ ".join(gt_parts)
        clauses.append(f"({ge_conj} ∧ ({gt_disj}))")

    # Goal: at least one candidate Pareto-dominates the reference profile
    prop = " ∨ ".join(clauses)

    # Tactic: try each disjunct via `first`
    or_inner = []
    for i in range(n):
        if i == 0:
            or_inner.append("exact Or.inl (by linarith)")
        else:
            or_inner.append("exact " + "Or.inr (" * i + "by linarith" + ")" * i)
    inner_tactic = (
        f"refine ⟨{', '.join('by linarith' for _ in range(n))}, ?_⟩; "
        f"first | {' | '.join(or_inner)}"
    )

    branch_tactics: list[str] = []
    for ci in range(len(candidates)):
        # Navigate to the ci-th disjunct: left for first, right;...;left, right;...;right for last
        if len(candidates) == 1:
            nav = ""
        elif ci == 0:
            nav = "left; "
        elif ci == len(candidates) - 1:
            nav = "right; " * ci
        else:
            nav = "right; " * ci + "left; "
        branch_tactics.append(f"({nav}{inner_tactic})")

    witness_tactic = (
        f"{intro}; first | {' | '.join(branch_tactics)}"
    )

    return Property(
        f"not_pareto_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) is NOT Pareto-optimal",
        [Obligation("not_pareto", quantified_goal(game, prop), witness_tactic)],
    )


def weak_dominance(
    game: ExtractedGame, dominant_strategy: str, dominated_strategy: str
) -> Property:
    """``dominant_strategy`` weakly dominates ``dominated_strategy`` for all players."""
    intro = intro_all(game)
    obs: list[Obligation] = []

    for pi, pname in enumerate(game.players):
        for oi, opp in enumerate(_opponent_profiles(game, pi)):
            dom_profile = _insert_strategy(opp, pi, dominant_strategy)
            alt_profile = _insert_strategy(opp, pi, dominated_strategy)
            dom_pay = _pay(game, dom_profile, pi)
            alt_pay = _pay(game, alt_profile, pi)
            obs.append(
                Obligation(
                    f"weak_{pname}_{oi}",
                    quantified_goal(game, f"{dom_pay} ≥ {alt_pay}"),
                    f"{intro}; linarith",
                )
            )

    # Build a disjunctive strict inequality over all (player, opponent) pairs
    # so the proof does not depend on fragile string comparison of payoffs.
    strict_clauses: list[str] = []
    for pi, pname in enumerate(game.players):
        for opp in _opponent_profiles(game, pi):
            dom_profile = _insert_strategy(opp, pi, dominant_strategy)
            alt_profile = _insert_strategy(opp, pi, dominated_strategy)
            dom_pay = _pay(game, dom_profile, pi)
            alt_pay = _pay(game, alt_profile, pi)
            strict_clauses.append(f"{dom_pay} > {alt_pay}")

    strict_prop = " ∨ ".join(strict_clauses)

    strict_branches: list[str] = []
    for i in range(len(strict_clauses)):
        if len(strict_clauses) == 1:
            nav = ""
        elif i == 0:
            nav = "left; "
        elif i == len(strict_clauses) - 1:
            nav = "right; " * i
        else:
            nav = "right; " * i + "left; "
        strict_branches.append(f"({nav}linarith)")

    obs.append(
        Obligation(
            "strict_witness",
            quantified_goal(game, strict_prop),
            f"{intro}; first | {' | '.join(strict_branches)}",
        )
    )

    return Property(
        f"weak_dom_{dominant_strategy}_{dominated_strategy}",
        f"{dominant_strategy.title()} weakly dominates {dominated_strategy.title()}",
        obs,
    )


def individual_rationality(game: ExtractedGame, strategy: str) -> Property:
    """Playing ``strategy`` always yields payoff >= 0 for every player."""
    intro = intro_all(game)
    obs: list[Obligation] = []

    for pi, pname in enumerate(game.players):
        for oi, opp in enumerate(_opponent_profiles(game, pi)):
            profile = _insert_strategy(opp, pi, strategy)
            pay = _pay(game, profile, pi)
            obs.append(
                Obligation(
                    f"ir_{pname}_{oi}",
                    quantified_goal(game, f"{pay} ≥ 0"),
                    f"{intro}; linarith",
                )
            )

    return Property(
        f"ir_{strategy}",
        f"Individual rationality ({strategy.title()})",
        obs,
    )


def max_welfare(game: ExtractedGame, *profile: str) -> Property:
    """``profile`` maximizes social welfare (sum of payoffs)."""
    intro = intro_all(game)
    n = len(game.players)

    ref_sum = " + ".join(_pay(game, profile, i) for i in range(n))

    obs: list[Obligation] = []
    for alt in _all_profiles(game):
        if alt == profile:
            continue
        alt_sum = " + ".join(_pay(game, alt, i) for i in range(n))
        label = "_".join(alt)
        obs.append(
            Obligation(
                f"welfare_vs_{label}",
                quantified_goal(game, f"{ref_sum} ≥ {alt_sum}"),
                f"{intro}; linarith",
            )
        )

    return Property(
        f"welfare_{'_'.join(profile)}",
        f"({', '.join(s.title() for s in profile)}) maximizes social welfare",
        obs,
    )


# ---------------------------------------------------------------------------
# Registry — deriveGame and fallback
# ---------------------------------------------------------------------------

_DG_REGISTRY: dict[str, Callable[..., Property]] = {
    "strict_dominance": _dg_strict_dominance,
    "nash": _dg_nash_equilibrium,
    "pareto": _dg_pareto_optimal,
    "not_pareto": _dg_not_pareto_optimal,
    "max_welfare": _dg_max_welfare,
}

REGISTRY: dict[str, Callable[..., Property]] = {
    "strict_dominance": strict_dominance,
    "nash": nash_equilibrium,
    "pareto": pareto_optimal,
    "not_pareto": not_pareto_optimal,
    "max_welfare": max_welfare,
    "weak_dominance": weak_dominance,
    "individual_rationality": individual_rationality,
}


def resolve_checks(
    game: ExtractedGame,
    checks: list[CheckAnnotation],
) -> list[Property]:
    """Look up each check in the registry and generate Properties.

    Uses deriveGame-based goals when func_repr_lean is available,
    falls back to arithmetic matrix goals otherwise.

    If a check has a tactic annotation, it overrides the generated tactic.
    """
    properties: list[Property] = []
    for check in checks:
        if game.func_repr_lean and check.property_name in _DG_REGISTRY:
            gen = _DG_REGISTRY[check.property_name]
        else:
            gen = REGISTRY.get(check.property_name)
            if gen is None:
                raise ValueError(
                    f"Unknown property '{check.property_name}' in @verif check "
                    f"(line {check.line_no}). "
                    f"Available: {', '.join(sorted(REGISTRY))}"
                )
        prop = gen(game, *check.args)

        # Override tactic if annotation provides one
        if check.tactic:
            prop = Property(
                prop.id,
                prop.description,
                [
                    Obligation(ob.name, ob.goal, check.tactic)
                    for ob in prop.obligations
                ],
            )

        properties.append(prop)
    return properties


# ---------------------------------------------------------------------------
# Game-mode @verif property resolution (payoff()-based formulas)
# ---------------------------------------------------------------------------

_PAYOFF_CALL_RE = re.compile(r"payoff\(([^)]+)\)")
_FORALL_PREFIX_RE = re.compile(r"^forall\s+([\w\s]+?)\s*,\s*")


def _replace_payoff_call(
    match: re.Match[str],
    game: ExtractedGame,
    game_lean_term: str,
) -> str:
    """Replace payoff(player, a1, a2) with Lean purePayoff access."""
    args = [a.strip() for a in match.group(1).split(",")]
    player_name = args[0]
    action_args = args[1:]
    try:
        player_idx = game.players.index(player_name)
    except ValueError:
        raise ValueError(
            f"payoff() references unknown player '{player_name}' — "
            f"available: {', '.join(game.players)}"
        ) from None

    lean_actions: list[str] = []
    for a in action_args:
        if a in game.strategy_map:
            lean_actions.append(_strat_to_bool(game, a))
        else:
            lean_actions.append(a)  # quantified Bool variable

    action_str = " ".join(lean_actions)
    return f"(({game_lean_term}).purePayoff {action_str}).utilities[{player_idx}]!"


def resolve_game_properties(
    game: ExtractedGame,
    props: list[PropertyAnnotation],
) -> list[Property]:
    """Build Property objects for @verif property annotations in game mode.

    Translates payoff(player, actions...) references to deriveGame/purePayoff
    Lean terms, with change tactic for proof.
    """
    properties: list[Property] = []
    g_term = _derive_game_term(game)
    m_term = _mkTwoByTwo_term(game)

    for prop in props:
        formula = prop.proposition

        # Extract forall Bool quantifiers
        forall_vars: list[str] = []
        fm = _FORALL_PREFIX_RE.match(formula)
        if fm:
            forall_vars = fm.group(1).split()
            formula = formula[fm.end():]

        # Replace payoff() calls in the formula — once for goal, once for change target
        def _repl_dg(m: re.Match[str]) -> str:
            return _replace_payoff_call(m, game, g_term)

        def _repl_m2(m: re.Match[str]) -> str:
            return _replace_payoff_call(m, game, m_term)

        goal_body = _lean_prop(_PAYOFF_CALL_RE.sub(_repl_dg, formula))
        change_body = _lean_prop(_PAYOFF_CALL_RE.sub(_repl_m2, formula))

        # Build full goal with param quantifiers
        intro = intro_all(game)
        params = " ".join(game.params)
        hyps = [_lean_prop(c) for c in game.constraints]

        if forall_vars:
            fv_str = " ".join(forall_vars)
            inner_goal = f"∀ ({fv_str} : Bool), {goal_body}"
            intro_fv = " ".join(forall_vars)
            full_intro = f"{intro} {intro_fv}"
        else:
            inner_goal = goal_body
            full_intro = intro

        goal = f"∀ ({params} : ℚ), " + " → ".join(hyps + [inner_goal])

        # Build tactic
        if forall_vars:
            tactic = (
                f"{full_intro}; "
                f"change {change_body}; "
                f"cases {forall_vars[0]}"
            )
            for fv in forall_vars[1:]:
                tactic += f" <;> cases {fv}"
            tactic += (
                f" <;> simp only [{_PAYOFF_LEMMAS}]"
                f" <;> linarith"
            )
        else:
            tactic = (
                f"{full_intro}; "
                f"change {change_body}; "
                f"simp only [{_PAYOFF_LEMMAS}]; "
                f"linarith"
            )

        ob = Obligation(prop.name, goal, tactic)
        properties.append(
            Property(prop.name, f"{prop.name}: {prop.proposition}", [ob])
        )

    return properties


# ---------------------------------------------------------------------------
# Property-mode resolution (direct constraints, no game model)
# ---------------------------------------------------------------------------


def _lean_prop(text: str) -> str:
    """Convert ASCII operators in a property proposition to Lean unicode."""
    return (
        text.replace(">=", "≥")
        .replace("<=", "≤")
        .replace("!=", "≠")
        .replace("->", "→")
        .replace("&&", "∧")
        .replace("||", "∨")
    )


_DIV_RE = re.compile(r"\([^()]+\)\s*/\s*\d+")


def _extract_div_terms(text: str) -> list[str]:
    """Extract Nat division subterms for Nat.zero_le hints."""
    terms: list[str] = []
    for m in _DIV_RE.finditer(text):
        terms.append(m.group(0).strip())
    return terms


def resolve_properties(
    ec: ExtractedConstraints,
    props: list[PropertyAnnotation],
) -> list[Property]:
    """Build Property objects from extracted constraints and user-written properties.

    Each property becomes one Obligation with goal:
        ∀ (all_vars : Nat), hyps → proposition
    """
    # Collect all variables: params + action_vars + lhs of definitions
    all_vars: list[str] = list(ec.params)
    for av in ec.action_vars:
        if av not in all_vars:
            all_vars.append(av)
    for defn in ec.definitions:
        lhs = defn.split("=")[0].strip()
        if lhs not in all_vars:
            all_vars.append(lhs)

    # Build hypotheses: constraints + extracted_constraints + definitions
    hyps: list[str] = []
    for c in ec.constraints:
        hyps.append(_lean_prop(c))
    for c in ec.extracted_constraints:
        hyps.append(_lean_prop(c))
    for d in ec.definitions:
        hyps.append(_lean_prop(d))

    var_str = " ".join(all_vars)

    # Detect division subterms in constraints for Nat.zero_le hints
    all_text = " ".join(hyps)
    div_terms = _extract_div_terms(all_text)

    properties: list[Property] = []
    for prop in props:
        # Convert proposition
        lean_proposition = _lean_prop(prop.proposition)

        # Build goal: ∀ (vars : Nat), hyp1 → hyp2 → ... → proposition
        goal = f"∀ ({var_str} : Nat), " + " → ".join(hyps + [lean_proposition])

        # Build tactic: try omega (handles Nat subtraction/division linearly)
        # then nlinarith with Nat.zero_le hints for division subterms.
        if div_terms:
            hints = ", ".join(f"Nat.zero_le ({t})" for t in div_terms)
            tactic = f"intros; first | omega | nlinarith [{hints}]"
        else:
            tactic = "intros; first | omega | nlinarith"

        ob = Obligation(prop.name, goal, tactic)
        properties.append(
            Property(prop.name, f"{prop.name}: {prop.proposition}", [ob])
        )

    return properties
