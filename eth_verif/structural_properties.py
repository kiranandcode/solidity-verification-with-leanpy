"""Generate Lean proof obligations for structural annotations.

Each structural annotation maps to a Lean ``native_decide`` goal that
evaluates a predicate on the concrete ``ContractModel.ContractRepr``.

Conditions are now typed ``CondExpr`` trees (not strings).  The predicates
``settlesOnCondition``, ``nftToRecipient``, and ``hasCheckMentioning``
operate on ``CondExpr`` values.
"""

from __future__ import annotations

import logging
from typing import TYPE_CHECKING

from eth_verif.cond_expr import CondExprData, cond_mentions, serialize_cond_expr
from eth_verif.lean_bridge import Obligation, Property

if TYPE_CHECKING:
    from eth_verif.annotations import StructuralAnnotation
    from eth_verif.structural_extract import ContractReprData

logger = logging.getLogger(__name__)


def _list_literal(items: list[str]) -> str:
    return "[" + ", ".join(f'"{item}"' for item in items) + "]"


def _c(repr_str: str) -> str:
    """Wrap the contract repr in parens for inline use."""
    return f"({repr_str})"


# ---------------------------------------------------------------------------
# Auto-detection helpers: derive field names from extracted contract data
# ---------------------------------------------------------------------------


def _find_write_field(repr_data: ContractReprData, func_name: str, hint: str) -> str | None:
    """Find a write field in func_name whose name contains *hint*."""
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for eff in path.effects:
                if eff.kind == "write" and hint in eff.args.get("field", ""):
                    return eff.args["field"]
    return None


def _find_transfer_field(repr_data: ContractReprData, func_name: str, kind: str) -> str | None:
    """Find the amount/recipient field of the first transfer of *kind* in func_name."""
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for eff in path.effects:
                if eff.kind == "transfer" and eff.args.get("kind") == kind:
                    return eff.args.get("amount") or eff.args.get("recipient")
    return None


def _cond_contains_string(cond: CondExprData, hint: str) -> bool:
    """Recursively check if any string-typed arg in the CondExprData tree contains *hint*."""
    for a in cond.args:
        if isinstance(a, str) and hint in a:
            return True
        if isinstance(a, CondExprData) and _cond_contains_string(a, hint):
            return True
        if isinstance(a, (list, tuple)):
            for item in a:
                if isinstance(item, CondExprData) and _cond_contains_string(item, hint):
                    return True
    return False


def _find_condition(repr_data: ContractReprData, func_name: str, hint: str) -> CondExprData | None:
    """Find a branch condition in func_name whose tree references *hint*."""
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for cond, _ in path.conditions:
                if cond_mentions(cond, hint):
                    return cond
    # Fallback: recursively search string-typed args in the AST
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for cond, _ in path.conditions:
                if _cond_contains_string(cond, hint):
                    return cond
    return None


def _find_nft_recipient(repr_data: ContractReprData, func_name: str) -> str | None:
    """Find the recipient of the first NFT transfer in func_name."""
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for eff in path.effects:
                if eff.kind == "transfer" and eff.args.get("kind") == "nft":
                    return eff.args.get("recipient")
    return None


def _find_check_keyword(repr_data: ContractReprData, func_name: str) -> str | None:
    """Find a distinctive keyword from require checks (for reserve enforcement).

    Searches the CondExpr tree for price/reserve-like variable names.
    """
    price_keywords = ("reservePrice", "reserve", "minPrice", "price", "Price")
    for f in repr_data.functions:
        if f.name != func_name:
            continue
        for path in f.paths:
            for eff in path.effects:
                if eff.kind == "check":
                    cond = eff.args.get("condition")
                    if isinstance(cond, CondExprData):
                        for keyword in price_keywords:
                            if cond_mentions(cond, keyword):
                                return keyword
    return None


def _detect_condition_branch(cond: CondExprData) -> bool:
    """Detect whether this condition gates on the true or false branch.

    For conditions like (.eq X (.typeConv "address" (.litInt 0))),
    the NFT transfer happens on the FALSE branch (when bidder != 0).
    For (.neq X ...), it happens on TRUE.
    """
    if cond.kind == "eq":
        return False  # NFT/transfer on FALSE branch of == check
    if cond.kind == "neq":
        return True  # NFT/transfer on TRUE branch of != check
    if cond.kind == "not":
        return not _detect_condition_branch(cond.args[0])
    if cond.kind == "and":
        return _detect_condition_branch(cond.args[0])
    if cond.kind == "or":
        return _detect_condition_branch(cond.args[0])
    if cond.kind in ("lt", "le", "gt", "ge"):
        return True
    logger.debug("_detect_condition_branch: unknown kind %r, defaulting to True", cond.kind)
    return True


# ---------------------------------------------------------------------------
# Property resolution
# ---------------------------------------------------------------------------


def resolve_structural(
    annots: list[StructuralAnnotation],
    repr_str: str,
    repr_data: ContractReprData | None = None,
) -> list[Property]:
    """Generate Properties from structural annotations and a Lean ContractRepr term."""
    properties: list[Property] = []
    _used_ids: set[str] = set()
    c = _c(repr_str)

    for sa in annots:
        ct = sa.check_type
        args = sa.args

        if ct == "reentrancy_protected":
            pred = f"ContractModel.allGuarded {c} {_list_literal(args)}"
            desc = f"Reentrancy protected: {', '.join(args)}"
        elif ct == "access_controlled":
            modifier = "onlyOwner"
            if repr_data and args:
                shared_mods: set[str] | None = None
                for f in repr_data.functions:
                    if f.name in args:
                        fmods = set(f.modifiers)
                        if shared_mods is None:
                            shared_mods = fmods
                        else:
                            shared_mods &= fmods
                if shared_mods:
                    for m in shared_mods:
                        if m not in ("nonReentrant", "whenPaused", "whenNotPaused", "initializer"):
                            modifier = m
                            break
            pred = f'ContractModel.accessControlled {c} {_list_literal(args)} "{modifier}"'
            desc = f"Access controlled ({modifier}): {', '.join(args)}"
        elif ct == "overflow_safe":
            pred = f"ContractModel.overflowSafe {c}"
            desc = "Overflow safe (solc >= 0.8)"
        elif ct == "cei_pattern":
            pred = f"ContractModel.ceiSafe {c} {_list_literal(args)}"
            desc = f"CEI safe (guarded): {', '.join(args)}"
        elif ct == "guard_blocks":
            pred = f"ContractModel.guardBlocks {c}"
            desc = "Reentrancy guard blocks re-entry"
        elif ct == "refund_integrity":
            if not args:
                logger.warning("structural refund_integrity requires a function name argument, skipping")
                continue
            func_name = args[0]
            field = args[1] if len(args) > 1 else None
            if field is None and repr_data:
                field = _find_write_field(repr_data, func_name, "amount")
            if field is None:
                logger.warning(
                    "refund_integrity: could not determine write field for '%s', skipping",
                    func_name,
                )
                continue
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f'| some f => ContractModel.refundBeforeWrite f "{field}"\n'
                f"| none => false)"
            )
            desc = f"Refund integrity: {func_name}"
        elif ct == "settlement_pays_amount":
            if not args:
                logger.warning("structural settlement_pays_amount requires a function name argument, skipping")
                continue
            func_name = args[0]
            # args[1] is reserved for future use (condition hint); args[2] overrides the transfer field
            field = args[2] if len(args) > 2 else None
            # Find the condition CondExpr and field from extracted paths
            cond_data: CondExprData | None = None
            if repr_data:
                cond_data = _find_condition(repr_data, func_name, "amount")
                if field is None:
                    for f in repr_data.functions:
                        if f.name != func_name:
                            continue
                        for path in f.paths:
                            for eff in path.effects:
                                if eff.kind == "transfer" and eff.args.get("kind") == "eth":
                                    amt = eff.args.get("amount", "")
                                    if amt:
                                        field = amt
                                        break
                            if field:
                                break
            if cond_data is None:
                logger.warning(
                    "settlement_pays_amount: could not find condition for '%s', skipping",
                    func_name,
                )
                continue
            if field is None:
                logger.warning(
                    "settlement_pays_amount: could not determine transfer field for '%s', skipping",
                    func_name,
                )
                continue
            cond_lean = serialize_cond_expr(cond_data)
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f"| some f => ContractModel.settlesOnCondition f "
                f'({cond_lean}) "{field}"\n'
                f"| none => false)"
            )
            desc = f"Settlement pays amount: {func_name}"
        elif ct == "nft_to_bidder":
            if not args:
                logger.warning("structural nft_to_bidder requires a function name argument, skipping")
                continue
            func_name = args[0]
            cond_data = None
            branch = False
            recipient = None
            if repr_data:
                recipient = _find_nft_recipient(repr_data, func_name)
                cond_data = _find_condition(repr_data, func_name, "address(0)")
                if cond_data is None:
                    # Try looking for address-0 related conditions
                    for f in repr_data.functions:
                        if f.name != func_name:
                            continue
                        for path in f.paths:
                            for cond, _ in path.conditions:
                                # Look for typeConv "address" (.litInt 0) patterns
                                if cond.kind in ("eq", "neq") and _has_zero_address(cond):
                                    cond_data = cond
                                    break
                            if cond_data:
                                break
                if cond_data is not None:
                    branch = _detect_condition_branch(cond_data)
            if cond_data is None:
                logger.warning(
                    "nft_to_bidder: could not find address-zero condition for '%s', skipping",
                    func_name,
                )
                continue
            if recipient is None:
                logger.warning(
                    "nft_to_bidder: could not find NFT recipient for '%s', skipping",
                    func_name,
                )
                continue
            cond_lean = serialize_cond_expr(cond_data)
            branch_str = "true" if branch else "false"
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f"| some f => ContractModel.nftToRecipient f "
                f"({cond_lean}) {branch_str} \"{recipient}\"\n"
                f"| none => false)"
            )
            desc = f"NFT to bidder: {func_name}"
        elif ct == "reserve_enforced":
            if not args:
                logger.warning("structural reserve_enforced requires a function name argument, skipping")
                continue
            func_name = args[0]
            keyword = args[1] if len(args) > 1 else None
            if keyword is None and repr_data:
                keyword = _find_check_keyword(repr_data, func_name)
            if keyword is None:
                logger.warning(
                    "reserve_enforced: could not find price/reserve keyword for '%s', skipping",
                    func_name,
                )
                continue
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f'| some f => ContractModel.hasCheckMentioning f "{keyword}"\n'
                f"| none => false)"
            )
            desc = f"Reserve enforced: {func_name}"
        elif ct == "calls_before_transfer":
            if len(args) < 2:
                logger.warning("structural calls_before_transfer requires func_name and called_func args, skipping")
                continue
            func_name, called_func = args[0], args[1]
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f'| some f => ContractModel.callsBeforeTransfer f "{called_func}"\n'
                f"| none => false)"
            )
            desc = f"{func_name} calls {called_func} before transfer"
        elif ct == "no_ext_before_write":
            if not args:
                logger.warning("structural no_ext_before_write requires a function name argument, skipping")
                continue
            func_name = args[0]
            pred = (
                f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                f"| some f => !ContractModel.hasExtCallBeforeWrite f\n"
                f"| none => false)"
            )
            desc = f"No external call before write: {func_name}"
        elif ct == "phase_guarded":
            for func_name in args:
                pred = (
                    f'(match ContractModel.getFunc {c} "{func_name}" with\n'
                    f'| some f => ContractModel.phaseGuarded f "_phase"\n'
                    f"| none => false)"
                )
                desc = f"Phase guarded: {func_name}"
                goal = f"{pred} = true"
                ob = Obligation(f"{ct}_{func_name}", goal, "native_decide")
                properties.append(Property(f"{ct}_{func_name}", desc, [ob]))
            continue
        elif ct == "only_func_transfers":
            func_list = ", ".join(f'"{f}"' for f in args)
            pred = f"ContractModel.onlyFuncTransfers {c} [{func_list}]"
            desc = f"Only these functions transfer ETH: {', '.join(args)}"
        else:
            continue

        prop_id = f"{ct}_{args[0]}" if args else ct
        if prop_id in _used_ids:
            suffix = 2
            while f"{prop_id}_{suffix}" in _used_ids:
                suffix += 1
            prop_id = f"{prop_id}_{suffix}"
        _used_ids.add(prop_id)

        goal = f"{pred} = true"
        ob = Obligation(prop_id, goal, "native_decide")
        properties.append(Property(prop_id, desc, [ob]))

    return properties


def resolve_game_structural(
    annots: list[StructuralAnnotation],
    game,
) -> list[Property]:
    """Generate Properties for structural annotations that need the payoff FuncRepr.

    These operate on the game's FuncRepr rather than the ContractRepr.
    """
    properties: list[Property] = []

    for sa in annots:
        ct = sa.check_type
        func_repr_lean = game.func_repr_lean

        if ct == "payoff_exhaustive" and func_repr_lean:
            goal = f"(ContractModel.payoffExhaustive ({func_repr_lean})) = true"
            desc = "Payoff function is exhaustive (covers all action profiles)"
            ob = Obligation(ct, goal, "native_decide")
            properties.append(Property(ct, desc, [ob]))
        elif ct == "no_unrelated_branches" and func_repr_lean:
            goal = f"(ContractModel.noUnrelatedBranches ({func_repr_lean})) = true"
            desc = "All branch conditions are action or player checks (no unrelated branches)"
            ob = Obligation(ct, goal, "native_decide")
            properties.append(Property(ct, desc, [ob]))
        elif ct == "payoff_deterministic" and func_repr_lean:
            goal = f"(ContractModel.payoffDeterministic ({func_repr_lean})) = true"
            desc = "Payoff function is deterministic (no conflicting paths)"
            ob = Obligation(ct, goal, "native_decide")
            properties.append(Property(ct, desc, [ob]))

    return properties


def _has_zero_address(cond: CondExprData) -> bool:
    """Check if a condition contains an address(0) pattern."""
    if cond.kind == "typeConv" and "address" in str(cond.args[0]):
        inner = cond.args[1]
        if isinstance(inner, CondExprData) and inner.kind == "litInt" and inner.args[0] == 0:
            return True
    if cond.kind in ("eq", "neq"):
        return _has_zero_address(cond.args[0]) or _has_zero_address(cond.args[1])
    if cond.kind == "not":
        return _has_zero_address(cond.args[0])
    if cond.kind in ("and", "or"):
        return _has_zero_address(cond.args[0]) or _has_zero_address(cond.args[1])
    return False
