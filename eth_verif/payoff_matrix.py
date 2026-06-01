"""Data classes for extracted game-theoretic structures."""

from __future__ import annotations

from dataclasses import dataclass, field


@dataclass(frozen=True)
class ExtractedGame:
    """An N-player, M-strategy game extracted from a Solidity contract."""

    players: list[str]  # e.g. ["alice", "bob"]
    strategies: list[str]  # e.g. ["cooperate", "defect"]
    params: list[str]  # e.g. ["s", "b"]
    constraints: list[str]  # e.g. ["s > 0", "b > 0", "b < s"]
    payoffs: dict[tuple[str, ...], tuple[str, ...]]
    # keys: strategy profile (len = N players), values: payoff exprs (len = N players)
    # e.g. {("cooperate","cooperate"): ("s","s"), ("cooperate","defect"): ("2*s - b","0"), ...}

    # Additional free ℚ variables beyond declared params (e.g. bid amount "a")
    # These get quantified in Lean goals: ∀ (v r a : ℚ), ...
    continuous_params: list[str] = field(default_factory=list)
    # Constraints on continuous params (e.g. "a >= r")
    continuous_constraints: list[str] = field(default_factory=list)
    # Modelling assumptions (not derived from contract, e.g. "a <= v")
    assumptions: list[str] = field(default_factory=list)

    # Serialized FuncRepr Lean term (for deriveGame-based proofs)
    func_repr_lean: str | None = None
    # Strategy name → Bool value mapping (e.g. {"cooperate": False, "defect": True})
    strategy_map: dict[str, bool] = field(default_factory=dict)

    # PayoffExpr trees per strategy profile, mirroring payoffs but preserving
    # the AST structure needed for exact definitional equality in Lean proofs.
    # Keys: strategy profile (same as payoffs), Values: tuple of PayoffExprData per player.
    payoff_expr_trees: dict[tuple[str, ...], tuple] = field(default_factory=dict)


@dataclass(frozen=True)
class ExtractedConstraints:
    """Constraints extracted from a contract for property-based verification.

    Used in property mode (settlement contracts with @verif property annotations)
    where no game model is built.
    """

    params: list[str]  # ["v", "r"]
    constraints: list[str]  # ["v > 0", "r > 0", "v > r"]
    extracted_constraints: list[str]  # ["bid >= r"] from require()
    definitions: list[str]  # ["amount = bid"] from state writes
    action_vars: list[str]  # ["bid"]
    settlement_summary: list[str] = field(default_factory=list)  # informational
