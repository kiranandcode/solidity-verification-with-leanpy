"""Terminal output formatting for verification reports."""

from __future__ import annotations

import sys
from typing import TextIO

from eth_verif.lean_bridge import VerificationReport


def print_report(report: VerificationReport, out: TextIO = sys.stdout) -> None:
    """Print the verification report."""
    out.write("\n=== Verification Report ===\n")

    for result in report.results:
        if result.status == "verified":
            symbol = "[+]"
            label = "VERIFIED"
        elif result.status == "error":
            symbol = "[!]"
            label = "ERROR"
        else:
            symbol = "[-]"
            label = "FAILED"

        out.write(f"  {symbol} {result.description}: {label}\n")
        if result.goal:
            # Truncate very long goals for readability
            goal_display = result.goal if len(result.goal) <= 200 else result.goal[:200] + "..."
            out.write(f"      goal: {goal_display}\n")
        if result.detail:
            out.write(f"      {result.detail}\n")

    out.write(
        f"\n  {report.verified_count}/{report.total_count} properties verified.\n\n"
    )
