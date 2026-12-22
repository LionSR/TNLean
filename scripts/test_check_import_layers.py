#!/usr/bin/env python3
"""Tests of the import-layer check and of the import-header reader."""

from __future__ import annotations

import unittest

import check_import_layers as layers
from lean_import_syntax import read_header


class HeaderTests(unittest.TestCase):
    def test_modifiers_comments_and_escaped_names(self) -> None:
        source = (
            "/- a /- nested -/ import No.A -/ module -- import No.B\n"
            "public\n import\nA.«B».C import/- c -/A.D\nmeta import all A.E"
        )
        self.assertEqual(read_header(source), (("A.B.C", "A.D", "A.E"), ""))

    def test_the_header_ends_at_the_first_other_command(self) -> None:
        for body in ('def t := "\nimport A.B\n"', "public section", "/-! doc -/ open A\nimport A.B"):
            with self.subTest(body=body):
                imports, rest = read_header("import A.A\n" + body)
                self.assertEqual(imports, ("A.A",))
                self.assertTrue(rest)

    def test_invalid_names_and_unterminated_comments(self) -> None:
        self.assertEqual(read_header("import A.0Invalid\n")[0], ())
        with self.assertRaises(ValueError):
            read_header("import A.B\n/- open")


class ImportLayerPolicyTests(unittest.TestCase):
    def test_layers_are_assigned_from_the_bottom_up(self) -> None:
        self.assertEqual(layers.layer_of("TNLean.Algebra.FinKronecker"), "algebra")
        self.assertEqual(layers.layer_of("TNLean.Circuit.LocalCircuit"), "circuit")
        self.assertEqual(layers.layer_of("TNLean.QCA.LocalAlgebra.Basic"), "cellular")
        self.assertEqual(layers.layer_of("TNLean.Network.Party.PartyNetwork"), "Network")
        self.assertIn("Network", layers.ALLOWED["PEPS/Graph"])
        self.assertIn("Network", layers.ALLOWED["MPS/Tensor"])
        self.assertNotIn("Network", layers.ALLOWED["circuit"])
        self.assertIsNone(layers.layer_of("TNLean.MPS.Defs"))

    def test_upward_and_sideways_imports_are_violations(self) -> None:
        sources = {
            "TNLean.Algebra.A": "import TNLean.Circuit.RegionSplit\ntheorem a : True := trivial\n",
            "TNLean.Circuit.RegionSplit": "import TNLean.Algebra.A\ndef e := 0\n",
            "TNLean.Circuit.LocalCircuit": (
                "import TNLean.Circuit.RegionSplit\nimport TNLean.QCA.StateSpace\n"
                "def c := 0\n"
            ),
            "TNLean.QCA.StateSpace": "import TNLean.MPS.Defs\ndef h := 0\n",
            "TNLean.MPS.Defs": "import TNLean.QCA.StateSpace\ndef t := 0\n",
        }
        self.assertEqual(
            layers.violations(sources),
            {
                "TNLean.Algebra.A -> TNLean.Circuit.RegionSplit",
                "TNLean.Circuit.LocalCircuit -> TNLean.QCA.StateSpace",
                "TNLean.QCA.StateSpace -> TNLean.MPS.Defs",
            },
        )

    def test_import_only_aggregators_are_exempt(self) -> None:
        sources = {
            "TNLean.QCA": "/- generated -/\nimport TNLean.QCA.LocalAlgebra\n",
            "TNLean.QCA.LocalAlgebra": "import TNLean.QCA.LocalAlgebra.Basic\n",
        }
        self.assertEqual(layers.violations(sources), set())

    def test_comments_do_not_hide_or_create_imports(self) -> None:
        sources = {
            "TNLean.Algebra.Hidden": (
                "import TNLean.MPS.Defs -- tensor definition\ntheorem a : True := trivial\n"
            ),
            "TNLean.Algebra.Commented": (
                "/- import TNLean.MPS.Defs\n  /- nested -/ import TNLean.PEPS.Defs -/\n"
                "-- import TNLean.Circuit.LocalCircuit\n"
                "theorem b : True := trivial\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources), {"TNLean.Algebra.Hidden -> TNLean.MPS.Defs"}
        )

    def test_import_modifiers_are_recognized(self) -> None:
        sources = {
            "TNLean.Algebra.A": "public import TNLean.MPS.Defs\ndef a := 0\n",
            "TNLean.Algebra.B": "public meta import TNLean.PEPS.Defs\ndef b := 0\n",
            "TNLean.Algebra.C": "import all TNLean.QCA.LocalAlgebra\ndef c := 0\n",
        }
        self.assertEqual(
            layers.violations(sources),
            {
                "TNLean.Algebra.A -> TNLean.MPS.Defs",
                "TNLean.Algebra.B -> TNLean.PEPS.Defs",
                "TNLean.Algebra.C -> TNLean.QCA.LocalAlgebra",
            },
        )

    def test_imports_are_followed_through_nested_aggregators(self) -> None:
        sources = {
            "TNLean.Circuit.Outer": "import TNLean.Circuit.Inner\n",
            "TNLean.Circuit.Inner": "-- wrapper\nimport TNLean.MPS.Defs\nimport TNLean.Circuit.Geometry\n",
            "TNLean.Circuit.Geometry": "def g := 0\n",
            "TNLean.Circuit.LocalCircuit": "import TNLean.Circuit.Outer\ndef c := 0\n",
            "TNLean.MPS.Defs": "def t := 0\n",
        }
        self.assertEqual(
            layers.violations(sources), {"TNLean.Circuit.LocalCircuit -> TNLean.MPS.Defs"}
        )

    def test_cellular_layer_may_import_circuits_but_not_networks(self) -> None:
        sources = {
            "TNLean.QCA.Example": (
                "import TNLean.Circuit.LocalCircuit\nimport TNLean.Network.Party.PartyNetwork\n"
                "def p := 0\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources),
            {"TNLean.QCA.Example -> TNLean.Network.Party.PartyNetwork"},
        )

    def test_subdirectory_orders_are_enforced(self) -> None:
        sources = {
            "TNLean.QCA.QuasiLocal.A": "import TNLean.QCA.Automorphism.B\ndef a := 0\n",
            "TNLean.QCA.Automorphism.B": "import TNLean.QCA.LocalAlgebra.C\ndef b := 0\n",
            "TNLean.QCA.LocalAlgebra.C": "def c := 0\n",
            "TNLean.PEPS.AreaLaw.Collar.Defs": "import TNLean.PEPS.AreaLaw.Collar.Scales.S\ndef d := 0\n",
            "TNLean.PEPS.AreaLaw.Collar.Scales.S": "def s := 0\n",
            "TNLean.PEPS.AreaLaw.Collar.Scales.T": "import TNLean.PEPS.AreaLaw.Collar.Defs\ndef t := 0\n",
            "TNLean.PEPS.AreaLaw.Polygons.Templates.P": (
                "import TNLean.PEPS.AreaLaw.Collar.Scales.S\nimport TNLean.PEPS.AreaLaw.Theorem\n"
                "def p := 0\n"
            ),
            "TNLean.PEPS.AreaLaw.Theorem": (
                "import TNLean.PEPS.AreaLaw.Polygons.Templates.P\ndef u := 0\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources),
            {
                "TNLean.QCA.QuasiLocal.A -> TNLean.QCA.Automorphism.B",
                "TNLean.PEPS.AreaLaw.Collar.Defs -> TNLean.PEPS.AreaLaw.Collar.Scales.S",
                "TNLean.PEPS.AreaLaw.Polygons.Templates.P -> TNLean.PEPS.AreaLaw.Theorem",
            },
        )
        self.assertEqual(layers.unordered_subdirectories(sources), set())
        sources["TNLean.QCA.Extra.E"] = "def e := 0\n"
        self.assertEqual(layers.unordered_subdirectories(sources), {"TNLean.QCA.Extra"})


class MutualDirectoryPolicyTests(unittest.TestCase):
    SOURCES = {
        "TNLean.MPS.Defs": "def t := 0\n",
        "TNLean.MPS.Core.Basic": "import TNLean.MPS.Defs\ndef c := 0\n",
        "TNLean.MPS.Core.Words.Eval": "import TNLean.MPS.Chain.Open\ndef e := 0\n",
        "TNLean.MPS.Chain.Open": "import TNLean.MPS.Core.Basic\ndef o := 0\n",
        "TNLean.QCA.Index": "import TNLean.MPS.Core.Basic\ndef q := 0\n",
    }

    def test_directories_are_taken_at_depth_two_only_below_the_deep_roots(self) -> None:
        self.assertEqual(layers.directory_of("TNLean.MPS.Core.Words.Eval"), "MPS/Core")
        self.assertEqual(layers.directory_of("TNLean.PEPS.AreaLaw.Geometry.CellFans"), "PEPS/AreaLaw")
        self.assertEqual(layers.directory_of("TNLean.MPS.Defs"), "MPS")
        self.assertEqual(layers.directory_of("TNLean.Circuit.Gates.Givens"), "Circuit")
        self.assertEqual(layers.directory_of("TNLean.QCA.LocalAlgebra.Basic"), "QCA")
        self.assertIsNone(layers.directory_of("TNLean.MPS"))

    def test_only_pairs_with_imports_in_both_directions_are_found(self) -> None:
        self.assertEqual(
            layers.mutual_directories(self.SOURCES),
            {
                "MPS/Chain <-> MPS/Core": (
                    "TNLean.MPS.Chain.Open -> TNLean.MPS.Core.Basic",
                    "TNLean.MPS.Core.Words.Eval -> TNLean.MPS.Chain.Open",
                )
            },
        )

    def test_an_import_that_closes_a_cycle_of_two_directories_fails(self) -> None:
        sources = dict(self.SOURCES)
        sources["TNLean.MPS.Core.Basic"] = (
            "import TNLean.MPS.Defs\nimport TNLean.QCA.Index -- new\ndef c := 0\n"
        )
        self.assertIn(
            "Directories import each other: MPS/Core <-> QCA (by "
            "TNLean.MPS.Core.Basic -> TNLean.QCA.Index and "
            "TNLean.QCA.Index -> TNLean.MPS.Core.Basic)",
            layers.policy_errors(sources),
        )

    def test_aggregators_are_expanded_as_imports_and_ignored_as_importers(self) -> None:
        sources = {
            "TNLean.QCA": "import TNLean.QCA.Index\nimport TNLean.Spectral.Gap\n",
            "TNLean.QCA.All": "import TNLean.Spectral.Gap\n",
            "TNLean.QCA.Index": "def q := 0\n",
            "TNLean.Spectral.Gap": "def g := 0\n",
            "TNLean.Spectral.Decay": "import TNLean.QCA\ndef d := 0\n",
        }
        # ``QCA/All`` imports ``Spectral`` but has no declarations, and the import
        # of the aggregator ``TNLean.QCA`` counts as its two re-exported modules.
        self.assertEqual(layers.mutual_directories(sources), {})
        sources["TNLean.QCA.Index"] = "import TNLean.Spectral.Gap\ndef q := 0\n"
        self.assertEqual(set(layers.mutual_directories(sources)), {"QCA <-> Spectral"})

    def test_commented_imports_and_modules_outside_directories_do_not_count(self) -> None:
        sources = {
            "TNLean.Root": "import TNLean.QCA.Index\ndef r := 0\n",
            "TNLean.QCA.Index": "import TNLean.Root\n-- import TNLean.Spectral.Gap\ndef q := 0\n",
            "TNLean.Spectral.Gap": "/- import TNLean.QCA.Index -/\nimport TNLean.QCA.Index\n",
        }
        self.assertEqual(layers.mutual_directories(sources), {})


class ExamplesImportPolicyTests(unittest.TestCase):
    def test_only_library_modules_importing_worked_examples_are_found(self) -> None:
        sources = {
            "TNLean.MPS.Examples.GHZ": "def ghz := 0\n",
            "TNLean.MPS.Examples.AKLT": "import TNLean.MPS.Examples.GHZ\ndef aklt := 0\n",
            "TNLean.MPS.MPU.Examples.Shift": "import TNLean.MPS.Examples.GHZ\ndef s := 0\n",
            "TNLean.MPS.Symmetry.Examples": "import TNLean.MPS.Defs\ndef named := 0\n",
            "TNLean.MPS.Preparation.GHZParent": "import TNLean.MPS.Examples.GHZ\ndef p := 0\n",
            "TNLean.PEPS.Blocking": "import TNLean.MPS.MPU.Examples.Shift\ndef b := 0\n",
            "TNLean.MPS.Defs": "-- import TNLean.MPS.Examples.GHZ\ndef t := 0\n",
        }
        self.assertTrue(layers.in_examples("TNLean.MPS.MPU.Examples.Shift"))
        # A module named ``Examples`` outside an ``Examples`` directory is a library module.
        self.assertFalse(layers.in_examples("TNLean.MPS.Symmetry.Examples"))
        self.assertEqual(
            layers.examples_imports(sources),
            {
                "TNLean.MPS.Preparation.GHZParent -> TNLean.MPS.Examples.GHZ",
                "TNLean.PEPS.Blocking -> TNLean.MPS.MPU.Examples.Shift",
            },
        )

    def test_examples_reached_through_an_aggregator_are_found(self) -> None:
        sources = {
            "TNLean.MPS.Examples": "import TNLean.MPS.Examples.GHZ\n",
            "TNLean.MPS.Examples.GHZ": "def ghz := 0\n",
            "TNLean.MPS": "import TNLean.MPS.Examples\n",
            "TNLean.QCA.Index": "import TNLean.MPS.Examples\ndef q := 0\n",
        }
        self.assertEqual(
            layers.examples_imports(sources), {"TNLean.QCA.Index -> TNLean.MPS.Examples.GHZ"}
        )


if __name__ == "__main__":
    unittest.main()
