/-
Minimal shared-library entrypoint for LeanPy.Kernel.

This lean_lib is compiled as a shared library (`.dylib`) so that
`lean_py.LeanLibrary.from_lake(…, "KernelBridge")` can load it.
The heavy ContractVerif / Mathlib modules are then imported at
runtime via `k.load(["ContractVerif"])`, which reads `.olean` files.
-/
import LeanPy
import LeanPy.Kernel

#export_python_registry "KernelBridge"
