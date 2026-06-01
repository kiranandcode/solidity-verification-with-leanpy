"""Tests for eth_verif.cond_expr — Python mirrors of Lean functions."""

import pytest

from eth_verif.cond_expr import (
    CondExprData,
    GameConfigData,
    PayoffExprData,
    eval_cond_bool,
    find_payoff,
    get_player_from_cond,
    payoff_expr_to_lean_q,
    serialize_cond_expr,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _var(name: str) -> CondExprData:
    return CondExprData("var", (name,))


def _litBool(v: bool) -> CondExprData:
    return CondExprData("litBool", (v,))


def _not(c: CondExprData) -> CondExprData:
    return CondExprData("not", (c,))


def _and(l: CondExprData, r: CondExprData) -> CondExprData:
    return CondExprData("and", (l, r))


def _or(l: CondExprData, r: CondExprData) -> CondExprData:
    return CondExprData("or", (l, r))


def _eq(l: CondExprData, r: CondExprData) -> CondExprData:
    return CondExprData("eq", (l, r))


# ---------------------------------------------------------------------------
# eval_cond_bool
# ---------------------------------------------------------------------------


class TestEvalCondBool:
    def test_var_found(self):
        assert eval_cond_bool({"x": True}, _var("x")) is True

    def test_var_missing(self):
        assert eval_cond_bool({}, _var("x")) is None

    def test_litBool_true(self):
        assert eval_cond_bool({}, _litBool(True)) is True

    def test_litBool_false(self):
        assert eval_cond_bool({}, _litBool(False)) is False

    def test_not_true(self):
        assert eval_cond_bool({"x": True}, _not(_var("x"))) is False

    def test_not_none(self):
        assert eval_cond_bool({}, _not(_var("x"))) is None

    def test_and_true_true(self):
        assert eval_cond_bool({"x": True, "y": True}, _and(_var("x"), _var("y"))) is True

    def test_and_true_false(self):
        assert eval_cond_bool({"x": True, "y": False}, _and(_var("x"), _var("y"))) is False

    def test_and_none_left(self):
        """None on left propagates — mirrors Lean Option.bind short-circuit on none."""
        assert eval_cond_bool({"y": True}, _and(_var("x"), _var("y"))) is None

    def test_and_none_right(self):
        """None on right propagates — mirrors Lean Option.bind short-circuit on none."""
        assert eval_cond_bool({"x": True}, _and(_var("x"), _var("y"))) is None

    def test_and_false_none(self):
        """CRITICAL: and(false, None) → None, NOT false.

        Both Python and Lean use eager evaluation.  Lean's `do`-bind on Option
        only short-circuits on `none`, not on concrete boolean values.  So
        `and(false, none)` returns `none`, matching Python's behavior.
        """
        assert eval_cond_bool({"x": False}, _and(_var("x"), _var("y"))) is None

    def test_or_false_true(self):
        assert eval_cond_bool({"x": False, "y": True}, _or(_var("x"), _var("y"))) is True

    def test_or_none_propagates(self):
        assert eval_cond_bool({"x": False}, _or(_var("x"), _var("y"))) is None

    def test_or_true_none(self):
        """or(true, None) → None (eager evaluation, same as Lean)."""
        assert eval_cond_bool({"x": True}, _or(_var("x"), _var("y"))) is None

    def test_non_boolean_returns_none(self):
        """Non-boolean kinds (litInt, eq, etc.) return None."""
        assert eval_cond_bool({}, CondExprData("litInt", (42,))) is None
        assert eval_cond_bool({}, _eq(_var("a"), _var("b"))) is None


# ---------------------------------------------------------------------------
# get_player_from_cond
# ---------------------------------------------------------------------------


class TestGetPlayerFromCond:
    def test_eq_rhs_match(self):
        cond = _eq(_var("sender"), _var("_alice"))
        assert get_player_from_cond(cond, ["_alice", "_bob"]) == 0

    def test_eq_lhs_match(self):
        cond = _eq(_var("_bob"), _var("other"))
        assert get_player_from_cond(cond, ["_alice", "_bob"]) == 1

    def test_no_match(self):
        cond = _eq(_var("x"), _var("y"))
        assert get_player_from_cond(cond, ["_alice", "_bob"]) is None

    def test_non_eq(self):
        assert get_player_from_cond(_var("_alice"), ["_alice"]) is None


# ---------------------------------------------------------------------------
# find_payoff
# ---------------------------------------------------------------------------


class _PathStub:
    """Minimal stand-in for ExecPathData."""
    def __init__(self, conditions, return_value=None):
        self.conditions = conditions
        self.return_value = return_value


class TestFindPayoff:
    def test_empty_paths_returns_lit0(self):
        config = GameConfigData(["aD"], ["_alice"], ["s"])
        result = find_payoff([], config, [True], 0)
        assert result == PayoffExprData("lit", (0,))

    def test_action_condition_matching(self):
        ret = PayoffExprData("param", (0,))
        path = _PathStub(
            conditions=[(_var("aD"), True)],
            return_value=ret,
        )
        config = GameConfigData(["aD"], ["_alice"], ["s"])
        assert find_payoff([path], config, [True], 0) == ret

    def test_action_condition_mismatch_falls_through(self):
        ret = PayoffExprData("param", (0,))
        path = _PathStub(conditions=[(_var("aD"), True)], return_value=ret)
        config = GameConfigData(["aD"], ["_alice"], ["s"])
        # action is False, but condition expects True → mismatch
        result = find_payoff([path], config, [False], 0)
        assert result == PayoffExprData("lit", (0,))

    def test_player_condition_matching(self):
        ret = PayoffExprData("lit", (5,))
        path = _PathStub(
            conditions=[(_eq(_var("sender"), _var("_alice")), True)],
            return_value=ret,
        )
        config = GameConfigData(["aD"], ["_alice", "_bob"], ["s"])
        # player_idx=0 is _alice, branch=True → match
        assert find_payoff([path], config, [True], 0) == ret

    def test_none_return_value_gives_lit0(self):
        path = _PathStub(conditions=[], return_value=None)
        config = GameConfigData(["aD"], ["_alice"], ["s"])
        assert find_payoff([path], config, [True], 0) == PayoffExprData("lit", (0,))


# ---------------------------------------------------------------------------
# payoff_expr_to_lean_q
# ---------------------------------------------------------------------------


class TestPayoffExprToLeanQ:
    def test_param(self):
        p = PayoffExprData("param", (0,))
        assert payoff_expr_to_lean_q(p, ["s", "b"]) == "s"

    def test_param_out_of_range(self):
        p = PayoffExprData("param", (5,))
        assert payoff_expr_to_lean_q(p, ["s"]) == "(0 : ℚ)"

    def test_lit_zero(self):
        p = PayoffExprData("lit", (0,))
        assert payoff_expr_to_lean_q(p, []) == "(0 : ℚ)"

    def test_lit_positive(self):
        p = PayoffExprData("lit", (3,))
        assert payoff_expr_to_lean_q(p, []) == "(3 : ℚ)"

    def test_lit_negative(self):
        p = PayoffExprData("lit", (-2,))
        assert payoff_expr_to_lean_q(p, []) == "(-2 : ℚ)"

    def test_nested_binary(self):
        """s + (s - b) — matches evalPayoff parenthesization."""
        p = PayoffExprData(
            "add",
            (
                PayoffExprData("param", (0,)),
                PayoffExprData(
                    "sub",
                    (PayoffExprData("param", (0,)), PayoffExprData("param", (1,))),
                ),
            ),
        )
        result = payoff_expr_to_lean_q(p, ["s", "b"])
        assert result == "(s - (s - b))" or result == "(s + (s - b))"
        # The actual result depends on the outer op
        assert result == "(s + (s - b))"

    def test_unknown_kind_returns_zero(self):
        p = PayoffExprData("unknown", ())
        assert payoff_expr_to_lean_q(p, []) == "(0 : ℚ)"


# ---------------------------------------------------------------------------
# serialize_cond_expr
# ---------------------------------------------------------------------------


class TestSerializeCondExpr:
    def test_var(self):
        result = serialize_cond_expr(_var("x"))
        assert result == 'ContractModel.CondExpr.var "x"'

    def test_litBool_true(self):
        result = serialize_cond_expr(_litBool(True))
        assert result == "ContractModel.CondExpr.litBool true"

    def test_litBool_false(self):
        result = serialize_cond_expr(_litBool(False))
        assert result == "ContractModel.CondExpr.litBool false"

    def test_litInt(self):
        result = serialize_cond_expr(CondExprData("litInt", (42,)))
        assert result == "ContractModel.CondExpr.litInt 42"

    def test_litInt_negative(self):
        result = serialize_cond_expr(CondExprData("litInt", (-1,)))
        assert result == "ContractModel.CondExpr.litInt (-1)"

    def test_not(self):
        result = serialize_cond_expr(_not(_var("x")))
        assert 'ContractModel.CondExpr.not' in result

    def test_and(self):
        result = serialize_cond_expr(_and(_var("a"), _var("b")))
        assert 'ContractModel.CondExpr.and' in result

    def test_unknown_kind_raises(self):
        c = CondExprData("bogus", ("stuff",))
        with pytest.raises(ValueError, match="Unknown CondExpr kind"):
            serialize_cond_expr(c)
