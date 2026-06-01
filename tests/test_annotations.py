"""Tests for eth_verif.annotations — parsing robustness."""

import warnings

from eth_verif.annotations import parse_annotations


def _make_source(*lines: str) -> str:
    return "\n".join(lines)


class TestActionParsing:
    def test_no_spaces(self):
        src = _make_source(
            "// @verif action cooperate=false defect=true",
            "bool public _aliceAction;",
        )
        annots = parse_annotations(src)
        assert len(annots.actions) == 1
        assert annots.actions[0].strategy_map == {"cooperate": False, "defect": True}

    def test_spaces_around_equals(self):
        src = _make_source(
            "// @verif action cooperate = false defect = true",
            "bool public _aliceAction;",
        )
        annots = parse_annotations(src)
        assert len(annots.actions) == 1
        assert annots.actions[0].strategy_map == {"cooperate": False, "defect": True}

    def test_mixed_spacing(self):
        src = _make_source(
            "// @verif action cooperate=false defect = true",
            "bool public _aliceAction;",
        )
        annots = parse_annotations(src)
        assert len(annots.actions) == 1
        assert annots.actions[0].strategy_map == {"cooperate": False, "defect": True}


class TestDuplicateSettleWarning:
    def test_warns_on_duplicate(self):
        src = _make_source(
            "// @verif settle func1",
            "// @verif settle func2",
        )
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always")
            annots = parse_annotations(src)

        assert annots.settle is not None
        assert annots.settle.func_name == "func2"
        overwrite_warnings = [x for x in w if "overwrites" in str(x.message)]
        assert len(overwrite_warnings) == 1


class TestInvalidBooleanWarning:
    def test_warns_on_non_boolean(self):
        src = _make_source(
            "// @verif action cooperate=maybe defect=true",
            "bool public _aliceAction;",
        )
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always")
            annots = parse_annotations(src)

        assert len(annots.actions) == 1
        bool_warnings = [x for x in w if "not 'true' or 'false'" in str(x.message)]
        assert len(bool_warnings) == 1
