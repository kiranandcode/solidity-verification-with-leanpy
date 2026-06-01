"""CLI entry point: verify-pd <contract.sol>"""

from __future__ import annotations

import sys
from pathlib import Path

import click

from eth_verif.annotations import (
    AnnotationError,
    parse_annotations,
    validate_annotations,
)
from eth_verif.errors import UnsupportedContractError
from eth_verif.lean_bridge import LeanBridge, Property
from eth_verif.report import print_report
from eth_verif.slither_extract import extract_game



def _extract_structural(
    contract_path: Path,
    annots,
) -> tuple[list[Property], object, str]:
    """Extract and generate structural proof obligations (mode-independent).

    Returns (properties, repr_data, repr_str).
    """
    from eth_verif.structural_extract import extract_structural_context
    from eth_verif.structural_properties import resolve_structural

    click.echo("\n  Extracting execution paths with Slither...")
    repr_data, repr_str = extract_structural_context(str(contract_path))

    func_names = [f.name for f in repr_data.functions]
    click.echo(f"       Functions: {', '.join(func_names)}")
    for f in repr_data.functions:
        click.echo(f"         {f.name}: {len(f.paths)} path(s)")

    click.echo("\n  Generating structural proof obligations...")
    props = resolve_structural(annots.structurals, repr_str, repr_data)
    click.echo(f"       {len(props)} structural properties")
    return props, repr_data, repr_str


def _detect_state_changing_funcs(repr_data) -> list[str]:
    """Non-view functions with write effects."""
    result = []
    for f in repr_data.functions:
        if f.is_view:
            continue
        for path in f.paths:
            if any(e.kind == "write" for e in path.effects):
                result.append(f.name)
                break
    return result


def _detect_transfer_funcs(repr_data) -> list[str]:
    """Functions with ETH transfer effects."""
    result = []
    for f in repr_data.functions:
        for path in f.paths:
            if any(
                e.kind == "transfer" and e.args.get("kind") == "eth"
                for e in path.effects
            ):
                result.append(f.name)
                break
    return result


def _has_phase_field(repr_data) -> bool:
    """Check if any function's effects reference a _phase variable."""
    for f in repr_data.functions:
        for path in f.paths:
            for e in path.effects:
                if e.kind == "check":
                    cond = e.args.get("condition")
                    if cond and _cond_mentions_phase(cond):
                        return True
    return False


def _cond_mentions_phase(cond) -> bool:
    """Recursively check if a CondExprData tree mentions _phase."""
    if not hasattr(cond, "kind"):
        return False
    if cond.kind == "var" and cond.args and cond.args[0] == "_phase":
        return True
    # Recurse into sub-expressions (args is a tuple)
    for v in cond.args:
        if hasattr(v, "kind") and _cond_mentions_phase(v):
            return True
    return False


def _auto_inject_protocol(
    annots,
    repr_data,
    repr_str: str,
    structural_props: list[Property],
) -> tuple[list[Property], bool]:
    """Auto-inject protocol structural properties (mode-independent).

    Returns (updated structural_props, has_protocol).
    """
    from eth_verif.annotations import StructuralAnnotation
    from eth_verif.structural_properties import resolve_structural

    protocol_annots: list[StructuralAnnotation] = []
    existing_structural_types = {s.check_type for s in annots.structurals}

    # phase_guarded for all state-changing functions (only if contract has _phase)
    if "phase_guarded" not in existing_structural_types and _has_phase_field(repr_data):
        sc_funcs = _detect_state_changing_funcs(repr_data)
        if sc_funcs:
            protocol_annots.append(StructuralAnnotation(
                check_type="phase_guarded", args=sc_funcs, line_no=0,
            ))

    # only_func_transfers: only specific functions transfer ETH
    if "only_func_transfers" not in existing_structural_types:
        tf_funcs = _detect_transfer_funcs(repr_data)
        if tf_funcs:
            protocol_annots.append(StructuralAnnotation(
                check_type="only_func_transfers", args=tf_funcs, line_no=0,
            ))

    # cei_pattern for functions with ETH transfers
    if "cei_pattern" not in existing_structural_types:
        tf_funcs = _detect_transfer_funcs(repr_data)
        if tf_funcs:
            protocol_annots.append(StructuralAnnotation(
                check_type="cei_pattern", args=tf_funcs, line_no=0,
            ))

    # calls_before_transfer: transfer funcs call payoff before transfer
    if "calls_before_transfer" not in existing_structural_types:
        payoff_name = annots.payoff.func_name if annots.payoff else None
        if payoff_name:
            tf_funcs = _detect_transfer_funcs(repr_data)
            for tf in tf_funcs:
                protocol_annots.append(StructuralAnnotation(
                    check_type="calls_before_transfer",
                    args=[tf, payoff_name],
                    line_no=0,
                ))

    if not protocol_annots:
        return structural_props, False

    click.echo("\n  Generating protocol structural obligations...")
    protocol_props = resolve_structural(protocol_annots, repr_str, repr_data)
    click.echo(f"       {len(protocol_props)} protocol properties")
    return list(structural_props) + protocol_props, len(protocol_props) > 0


@click.command()
@click.argument("contract", type=click.Path(exists=True, dir_okay=False))
@click.option(
    "--lean-dir",
    type=click.Path(exists=True, file_okay=False),
    default=None,
    help="Path to the Lean project directory (default: lean/ next to package)",
)
@click.option(
    "--debug",
    is_flag=True,
    default=False,
    help="Enable debug output for Lean bridge verification",
)
@click.option(
    "--lenient",
    is_flag=True,
    default=False,
    help="Warn instead of raising errors for unparseable conditions",
)
def main(contract: str, lean_dir: str | None, debug: bool, lenient: bool) -> None:
    """Formally verify game-theoretic properties of a Prisoner's Dilemma contract."""
    import os
    if debug:
        os.environ["LEAN_BRIDGE_DEBUG"] = "1"
    if lenient:
        os.environ["ETHEREUM_VERIF_LENIENT"] = "1"
    contract_path = Path(contract).resolve()
    lean_project = Path(lean_dir) if lean_dir else None

    # Step 0: Parse and validate annotations
    source = contract_path.read_text()
    annots = parse_annotations(source)
    errors = validate_annotations(annots)
    if errors:
        click.echo("  Missing or invalid @verif annotations:", err=True)
        for err in errors:
            click.echo(f"    - {err}", err=True)
        sys.exit(1)

    try:
        _run_main(contract_path, annots, lean_project)
    except UnsupportedContractError as e:
        click.echo(f"\n  Unsupported contract feature detected:\n    {e}", err=True)
        sys.exit(1)


def _run_main(
    contract_path: Path,
    annots,
    lean_project: Path | None,
) -> None:
    """Main verification logic, separated for UnsupportedContractError handling."""

    has_arithmetic = len(annots.properties) > 0
    has_structural = len(annots.structurals) > 0
    has_checks = len(annots.checks) > 0

    # --- Structural extraction: always run ---
    structural_props: list[Property] = []
    repr_data = None
    repr_str = None
    try:
        structural_props, repr_data, repr_str = _extract_structural(contract_path, annots)
    except Exception as e:
        if annots.is_settlement_mode:
            # Settlement/property mode: structural extraction failure is non-fatal
            click.echo(f"  Structural extraction skipped: {e}")
        else:
            click.echo(f"  Error during structural extraction: {e}", err=True)
            sys.exit(1)

    # --- Auto-inject protocol structural properties (all modes) ---
    has_protocol = False
    if repr_data is not None and repr_str is not None:
        structural_props, has_protocol = _auto_inject_protocol(
            annots, repr_data, repr_str, structural_props,
        )

    is_game_mode = has_checks or (has_arithmetic and not annots.is_settlement_mode)

    if annots.is_settlement_mode and has_arithmetic:
        # Auction mode: same EVM execution model as game contracts
        from eth_verif.auction_properties import resolve_auction_checks
        from eth_verif.ir_serialize import serialize_function
        from eth_verif.slither_extract import _init_slither
        from eth_verif.sol_translate import translate_function
        from eth_verif.storage_layout import compute_layout

        click.echo("\n  Analyzing auction contract with Slither...")
        sl = _init_slither(str(contract_path))
        candidates = [
            c for c in sl.contracts
            if not c.is_interface and not c.is_library and not c.is_abstract
        ]
        if not candidates:
            click.echo("  Error: No concrete contract found", err=True)
            sys.exit(1)
        contract = candidates[-1]

        # Find the action function (e.g., createBid)
        target_func = None
        func_name = annots.action_fns[0].func_name if annots.action_fns else None
        if func_name:
            for f in contract.functions_declared:
                if f.name == func_name and f.nodes:
                    target_func = f
                    break
        if target_func is None:
            click.echo(f"  Error: Action function '{func_name}' not found", err=True)
            sys.exit(1)

        click.echo(f"       Action function: {target_func.name}")

        # Compute storage layout (with struct field support)
        layout = compute_layout(contract)

        # Serialize IR and translate to SolStmt (same pipeline as game mode)
        click.echo("\n  Serializing Slither IR to Lean IRFunc...")
        ir_func_lean = serialize_function(target_func, layout)

        click.echo("  Translating to Lean SolStmt...")
        stmt_lean = translate_function(target_func, layout)

        # Generate auction proof obligations
        click.echo("\n  Generating auction proof obligations...")
        auction_props = resolve_auction_checks(
            annots, target_func, layout, ir_func_lean, stmt_lean
        )
        click.echo(f"       {len(auction_props)} auction properties")

        all_properties = list(structural_props) + auction_props

        click.echo(f"\n  Verifying {len(all_properties)} properties in Lean...")
        bridge = LeanBridge(lean_project)
        try:
            report = bridge.verify(all_properties)
        except Exception as e:
            click.echo(f"  Error during verification: {e}", err=True)
            sys.exit(1)

        report.has_protocol_checks = has_protocol

    elif is_game_mode:
        # Game mode: translation-validated EVM verification
        from eth_verif.evm_properties import resolve_evm_checks, resolve_evm_user_properties
        from eth_verif.ir_serialize import serialize_function
        from eth_verif.slither_extract import _init_slither
        from eth_verif.sol_translate import translate_function
        from eth_verif.storage_layout import compute_layout

        click.echo("\n  Analyzing contract with Slither...")
        sl = _init_slither(str(contract_path))
        candidates = [
            c for c in sl.contracts
            if not c.is_interface and not c.is_library and not c.is_abstract
        ]
        if not candidates:
            click.echo("  Error: No concrete contract found", err=True)
            sys.exit(1)
        contract = candidates[-1]

        # Find payoff function
        payoff_func = None
        func_name = annots.payoff.func_name if annots.payoff else "_entitlement"
        for f in contract.functions_declared:
            if f.name == func_name and f.nodes:
                payoff_func = f
                break
        if payoff_func is None:
            click.echo(f"  Error: Payoff function '{func_name}' not found", err=True)
            sys.exit(1)

        click.echo(f"       Payoff function: {payoff_func.name}")

        # Compute storage layout
        layout = compute_layout(contract)

        # Serialize IR and translate to SolStmt
        click.echo("\n  Serializing Slither IR to Lean IRFunc...")
        ir_func_lean = serialize_function(payoff_func, layout)

        click.echo("  Translating to Lean SolStmt...")
        stmt_lean = translate_function(payoff_func, layout)

        # Generate EVM proof obligations (translation validation + game properties + solvency)
        click.echo("\n  Generating EVM proof obligations...")
        game_props = resolve_evm_checks(
            annots, payoff_func, layout, ir_func_lean, stmt_lean
        )

        # User-stated properties via EVMGame
        if annots.properties:
            # Build game term for user properties
            strategy_map = {}
            action_slots: list[int] = []
            for action in annots.actions:
                strategy_map.update(action.strategy_map)
                info = layout.get_slot(action.var_name)
                if info:
                    action_slots.append(info.slot)

            players = [p.name for p in annots.players]
            player_vars = {p.name: p.state_var for p in annots.players}
            player_addrs = {p.name: i + 1 for i, p in enumerate(annots.players)}
            contract_addr = len(annots.players) + 1

            param_values: dict[str, int] = {}
            for param in annots.params:
                info = layout.get_slot(param.var_name)
                if info and info.slot >= 0:
                    from eth_verif.evm_properties import _pick_concrete_param_value
                    param_values[param.var_name] = _pick_concrete_param_value(
                        param.symbol, annots
                    )

            from eth_verif.evm_properties import build_init_state
            init_state = build_init_state(
                layout, param_values, player_addrs, player_vars, contract_addr
            )
            param_name = payoff_func.parameters[0].name if payoff_func.parameters else "who"

            if len(action_slots) >= 2:
                game_term = (
                    f"(EVMGame.deriveReturnGame ({stmt_lean}) "
                    f"(BitVec.ofNat 256 {action_slots[0]}) (BitVec.ofNat 256 {action_slots[1]}) "
                    f'"{param_name}" '
                    f"(BitVec.ofNat 160 {player_addrs[players[0]]}) "
                    f"(BitVec.ofNat 160 {player_addrs[players[1]]}) "
                    f"(BitVec.ofNat 160 {contract_addr}) "
                    f"({init_state}) "
                    f"1000)"
                )

                click.echo("  Generating user-stated property obligations...")
                user_props = resolve_evm_user_properties(
                    annots, game_term, strategy_map, players
                )
                click.echo(f"       {len(user_props)} user-stated properties")
                game_props.extend(user_props)

        click.echo(f"       {len(game_props)} EVM properties total")

        # Auto-inject well-formedness via ContractModel (payoff_exhaustive, etc.)
        game_structurals = []
        game_structural_types = {"payoff_exhaustive", "payoff_deterministic"}
        for s in annots.structurals:
            if s.check_type in game_structural_types:
                game_structurals.append(s)

        # Need FuncRepr for well-formedness — extract game for it
        wf_props: list[Property] = []
        try:
            game = extract_game(str(contract_path))
        except Exception:
            game = None
        if game is not None and game.func_repr_lean:
            from eth_verif.annotations import StructuralAnnotation

            existing_types = {s.check_type for s in game_structurals}
            for mandatory in ("payoff_exhaustive", "payoff_deterministic", "no_unrelated_branches"):
                if mandatory not in existing_types:
                    game_structurals.append(StructuralAnnotation(check_type=mandatory, args=[], line_no=0))
            if game_structurals:
                from eth_verif.structural_properties import resolve_game_structural

                click.echo("\n  Generating well-formedness obligations...")
                wf_props = resolve_game_structural(game_structurals, game)
                click.echo(f"       {len(wf_props)} well-formedness properties")

        all_properties = list(structural_props) + wf_props + game_props

        click.echo(f"\n  Verifying {len(all_properties)} properties in Lean...")
        bridge = LeanBridge(lean_project)
        try:
            report = bridge.verify(all_properties)
        except Exception as e:
            click.echo(f"  Error during verification: {e}", err=True)
            sys.exit(1)

        report.payoff_func_name = payoff_func.name
        report.has_protocol_checks = has_protocol
        # Collect concrete param values for report
        from eth_verif.evm_properties import _pick_concrete_param_value as _pick
        report_params: dict[str, int] = {}
        for param in annots.params:
            report_params[param.var_name] = _pick(param.symbol, annots)
        report.param_values = report_params

    elif structural_props:
        # Structural-only mode
        click.echo(f"\n  Verifying {len(structural_props)} properties in Lean...")
        bridge = LeanBridge(lean_project)
        try:
            report = bridge.verify(structural_props)
        except Exception as e:
            click.echo(f"  Error during verification: {e}", err=True)
            sys.exit(1)

        report.has_protocol_checks = has_protocol

    else:
        click.echo("  No properties to verify.", err=True)
        sys.exit(1)

    print_report(report)

    if not report.all_verified:
        sys.exit(1)


if __name__ == "__main__":
    main()
