"""Formal verification of game-theoretic properties in Solidity contracts."""

import shutil
import subprocess

# Workaround: lean_py calls subprocess.check_output(["lean", ...]) at import
# time. If CWD contains a `lean/` directory, the OS may try to exec it and
# raise PermissionError. Resolve `lean` to its full path preemptively.
_orig_check_output = subprocess.check_output


def _safe_check_output(cmd, *args, **kwargs):
    if isinstance(cmd, (list, tuple)) and cmd and cmd[0] == "lean":
        lean_bin = shutil.which("lean")
        if lean_bin:
            cmd = list(cmd)
            cmd[0] = lean_bin
    return _orig_check_output(cmd, *args, **kwargs)


subprocess.check_output = _safe_check_output
