"""Bridge between Python payoff extraction and Lean 4 formal verification.

Constructs proof obligations from an ExtractedGame and discharges them
via lean.py kernel (interactive goal_create / try_tactic).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

from eth_verif.payoff_matrix import ExtractedGame

LEAN_PROJECT_DIR = Path(__file__).resolve().parent.parent / "lean"


@dataclass(frozen=True)
class Obligation:
    """A single proof obligation (goal + tactic) sent to the kernel."""

    name: str
    goal: str
    tactic: str


@dataclass(frozen=True)
class Property:
    """A high-level game-theoretic property, decomposed into obligations."""

    id: str
    description: str
    obligations: list[Obligation]


@dataclass
class ObligationResult:
    name: str
    description: str
    status: Literal["verified", "failed", "error"]
    detail: str = ""
    goal: str = ""


@dataclass
class VerificationReport:
    game: ExtractedGame | None = None
    results: list[ObligationResult] = field(default_factory=list)
    payoff_func_name: str | None = None
    has_protocol_checks: bool = False
    param_values: dict[str, int] | None = None

    @property
    def all_verified(self) -> bool:
        return all(r.status == "verified" for r in self.results)

    @property
    def verified_count(self) -> int:
        return sum(1 for r in self.results if r.status == "verified")

    @property
    def total_count(self) -> int:
        return len(self.results)


# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------


class LeanBridge:
    """Manages Lean 4 verification via lean.py kernel."""

    def __init__(self, lean_project_dir: Path | None = None):
        self._project_dir = lean_project_dir or LEAN_PROJECT_DIR

    def _ensure_built(self) -> None:
        lakefile_lean = self._project_dir / "lakefile.lean"
        lakefile_toml = self._project_dir / "lakefile.toml"
        if not lakefile_lean.exists() and not lakefile_toml.exists():
            raise FileNotFoundError(f"Lean project not found at {self._project_dir}")

    def verify(
        self, properties: list[Property], game: ExtractedGame | None = None
    ) -> VerificationReport:
        """Verify the given properties via lean.py kernel.

        Uses a single kernel with sorry-free modules (CompileIR, EVMGame,
        ContractModel). All proofs use native_decide.
        """
        from lean_py import LeanLibrary
        from lean_py.kernel import Kernel
        from lean_py.utils import run_command

        self._ensure_built()

        try:
            lib = LeanLibrary.from_lake(str(self._project_dir), "KernelBridge", build=True)
        except Exception as exc:
            raise RuntimeError(
                f"Failed to load Lean library from {self._project_dir}: {exc}\n"
                f"Try running `cd {self._project_dir} && lake build` manually."
            ) from exc
        try:
            sp = run_command(
                ["lake", "env", "printenv", "LEAN_PATH"],
                cwd=str(self._project_dir),
            )
        except Exception as exc:
            raise RuntimeError(
                f"Failed to resolve LEAN_PATH: {exc}\n"
                f"Ensure `lake` is on PATH and the project builds cleanly."
            ) from exc

        # Single kernel: load sorry-free modules only
        k = Kernel(lib)
        k.init_search(sp)
        k.load(["ContractVerif.CompileIR", "ContractVerif.EVMGame",
                "ContractVerif.AuctionGame",
                "ContractVerif.ContractModel", "ContractVerif.Arith"])

        report = VerificationReport(game=game)

        import os
        _debug = os.environ.get("LEAN_BRIDGE_DEBUG", "")

        for prop in properties:
            all_ok = True
            infra_error: str | None = None
            failed_ob_name: str | None = None
            for ob in prop.obligations:
                if _debug:
                    print(f"\n[DEBUG] Obligation: {ob.name}")
                    print(f"[DEBUG] Goal: {ob.goal[:300]}...")
                    print(f"[DEBUG] Tactic: {ob.tactic[:300]}...")
                try:
                    state = k.goal_create(ob.goal)
                    result = state.try_tactic(ob.tactic)
                    if _debug:
                        print(f"[DEBUG] Result: {result}")
                        if result is not None:
                            print(f"[DEBUG] Result.state: {getattr(result, 'state', 'N/A')}")
                    if result is None or getattr(result, 'state', None) is None or not result.state.is_solved():
                        all_ok = False
                        failed_ob_name = ob.name
                        if _debug:
                            print(f"[DEBUG] Tactic FAILED")
                        break
                except Exception as exc:
                    all_ok = False
                    infra_error = f"[{type(exc).__name__}] {exc} (obligation: {ob.name})"
                    if _debug:
                        print(f"[DEBUG] Exception: {infra_error}")
                    break

            if infra_error is not None:
                status: Literal["verified", "failed", "error"] = "error"
                detail = infra_error
            elif all_ok:
                status = "verified"
                detail = ""
            else:
                status = "failed"
                detail = f"tactic failed on obligation '{failed_ob_name}'"

            # Use the first obligation's goal as the representative goal string
            goal_str = prop.obligations[0].goal if prop.obligations else ""
            report.results.append(
                ObligationResult(prop.id, prop.description, status, detail, goal_str)
            )

        return report
