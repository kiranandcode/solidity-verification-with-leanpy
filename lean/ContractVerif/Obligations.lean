/-
  Verification obligation framework.

  Generic game-theoretic predicates are in GamePure (isNashAt, strictDomP1/P2,
  paretoAt, notParetoAt, maxWelfareAt).  These operate on any CoopDefectGame,
  including games derived from FuncRepr via deriveGame.

  The Python bridge generates per-obligation goals directly (arithmetic
  propositions discharged by linarith/nlinarith), so no bundle structure
  is required here.  This module re-exports GamePure for kernel access.
-/
import ContractVerif.GamePure
