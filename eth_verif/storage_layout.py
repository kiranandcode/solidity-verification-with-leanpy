"""Compute storage slot assignments for contract state variables.

Assigns each state variable a unique slot number. This is a SIMPLIFIED
layout (no packing) that avoids the complexity of Solidity's packed
storage. The initState function uses these slots to set up the initial
world state.

For the translation validation to work, the same slot mapping must be
used by ir_serialize.py, sol_translate.py, and evm_properties.py.
"""

from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from slither.core.declarations.contract import Contract
from slither.core.variables.state_variable import StateVariable


@dataclass
class VarSlotInfo:
    """Storage slot assignment for a state variable."""

    slot: int
    offset: int  # bit offset within slot (0 for unpacked)
    is_immutable: bool = False
    is_constant: bool = False
    constant_value: int | None = None


@dataclass
class StorageLayout:
    """Storage layout mapping for a contract."""

    var_slots: dict[str, VarSlotInfo] = field(default_factory=dict)
    struct_fields: dict[str, dict[str, int]] = field(default_factory=dict)

    def get_slot(self, var_name: str) -> VarSlotInfo | None:
        return self.var_slots.get(var_name)

    def get_struct_field_slot(self, var_name: str, field_name: str) -> int | None:
        """Get the storage slot for a struct field.

        Returns base_slot + field_offset, or None if not a known struct field.
        """
        base = self.var_slots.get(var_name)
        fields = self.struct_fields.get(var_name)
        if base and fields and field_name in fields:
            return base.slot + fields[field_name]
        return None


def _get_struct_fields(sv: StateVariable) -> dict[str, int] | None:
    """Extract struct field→slot_offset mapping for a struct-typed state variable.

    Each uint256/int256 field gets +1 slot offset. Address and bool at the end
    may pack into the same slot. For simplicity, each field gets its own slot
    unless they are address+bool which pack together.
    """
    from slither.core.solidity_types.user_defined_type import UserDefinedType
    from slither.core.declarations.structure import Structure

    sv_type = sv.type
    if isinstance(sv_type, UserDefinedType) and isinstance(sv_type.type, Structure):
        struct = sv_type.type
        fields: dict[str, int] = {}
        offset = 0
        prev_type_size = 256  # bits

        for elem in struct.elems_ordered:
            elem_type = str(elem.type)
            if elem_type in ("address", "address payable"):
                elem_size = 160
            elif elem_type == "bool":
                elem_size = 8
            elif elem_type.startswith("uint") or elem_type.startswith("int"):
                # Extract bit size from type name
                try:
                    bits = int(elem_type.replace("uint", "").replace("int", ""))
                except ValueError:
                    bits = 256
                elem_size = bits
            else:
                elem_size = 256

            # Simple packing: if previous and current fit in 256 bits, same slot
            if offset > 0 and prev_type_size + elem_size <= 256 and prev_type_size < 256:
                # Pack with previous (same slot offset)
                fields[elem.name] = offset - 1 if offset > 0 else 0
                prev_type_size += elem_size
            else:
                fields[elem.name] = offset
                offset += 1
                prev_type_size = elem_size

        return fields
    return None


def compute_layout(contract: Contract) -> StorageLayout:
    """Compute a simple storage layout from a Slither Contract.

    Each non-constant, non-immutable state variable gets a unique slot.
    Struct-typed variables get multiple slots (one per field, with packing).
    Immutable variables get synthetic slots (starting at 100).
    Constants get their literal value recorded.
    """
    layout = StorageLayout()
    slot = 0
    immutable_slot = 100  # synthetic slots for immutables

    for sv in contract.state_variables_ordered:
        if sv.is_constant:
            # Constants: no storage slot, record the value
            val = _get_constant_value(sv)
            layout.var_slots[sv.name] = VarSlotInfo(
                slot=-1,
                offset=0,
                is_constant=True,
                constant_value=val,
            )
        elif sv.is_immutable:
            # Immutables: synthetic slot
            layout.var_slots[sv.name] = VarSlotInfo(
                slot=immutable_slot,
                offset=0,
                is_immutable=True,
            )
            immutable_slot += 1
        else:
            # Check for struct type
            struct_fields = _get_struct_fields(sv)
            if struct_fields:
                layout.var_slots[sv.name] = VarSlotInfo(
                    slot=slot,
                    offset=0,
                )
                layout.struct_fields[sv.name] = struct_fields
                # Advance slot by number of unique slot offsets used
                n_slots = max(struct_fields.values()) + 1 if struct_fields else 1
                slot += n_slots
            else:
                # Regular storage variable: one slot each (no packing)
                layout.var_slots[sv.name] = VarSlotInfo(
                    slot=slot,
                    offset=0,
                )
                slot += 1

    return layout


def compute_layout_from_solc(
    contract: Contract, contract_path: str
) -> StorageLayout:
    """Compute storage layout using solc's --storage-layout output.

    Uses the REAL Solidity storage layout (including packing).
    Falls back to simple layout on error.
    """
    try:
        result = subprocess.run(
            ["solc", "--storage-layout", contract_path],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if result.returncode != 0:
            import warnings as _w
            _w.warn(
                "Could not compute solc storage layout, falling back to simple layout. "
                "Level 2 proofs may not reflect actual on-chain storage.",
                stacklevel=2,
            )
            return compute_layout(contract)

        # Parse the JSON storage layout from solc output
        output = result.stdout
        # Find the JSON in the output
        json_start = output.find('{"storage"')
        if json_start < 0:
            import warnings as _w
            _w.warn(
                "Could not compute solc storage layout, falling back to simple layout. "
                "Level 2 proofs may not reflect actual on-chain storage.",
                stacklevel=2,
            )
            return compute_layout(contract)

        layout_json = json.loads(output[json_start:])
        layout = StorageLayout()

        # Map solc layout entries
        for entry in layout_json.get("storage", []):
            name = entry["label"]
            slot = int(entry["slot"])
            byte_offset = int(entry["offset"])
            # Convert byte offset to bit offset for CompileIR
            bit_offset = byte_offset * 8
            layout.var_slots[name] = VarSlotInfo(
                slot=slot,
                offset=bit_offset,
            )

        # Handle immutables and constants (not in solc layout)
        immutable_slot = 100
        for sv in contract.state_variables_ordered:
            if sv.name in layout.var_slots:
                continue
            if sv.is_constant:
                val = _get_constant_value(sv)
                layout.var_slots[sv.name] = VarSlotInfo(
                    slot=-1,
                    offset=0,
                    is_constant=True,
                    constant_value=val,
                )
            elif sv.is_immutable:
                layout.var_slots[sv.name] = VarSlotInfo(
                    slot=immutable_slot,
                    offset=0,
                    is_immutable=True,
                )
                immutable_slot += 1

        return layout

    except (subprocess.TimeoutExpired, FileNotFoundError, json.JSONDecodeError):
        import warnings as _w
        _w.warn(
            "Could not compute solc storage layout, falling back to simple layout. "
            "Level 2 proofs may not reflect actual on-chain storage.",
            stacklevel=2,
        )
        return compute_layout(contract)


def _get_constant_value(sv: StateVariable) -> int | None:
    """Extract the integer value of a constant state variable."""
    expr = sv.expression
    if expr is None:
        return None
    try:
        # Slither stores the expression; try to evaluate it
        val = int(str(expr))
        return val
    except (ValueError, TypeError):
        return None
