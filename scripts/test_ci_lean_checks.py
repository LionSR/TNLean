#!/usr/bin/env python3
"""Tests for scripts/ci_lean_checks.py, with a stand-in `lake`."""

from __future__ import annotations

import contextlib
import io
import os
import tempfile
import time
import unittest
from pathlib import Path

import ci_lean_checks as ci


class CheckTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.root)
        self.addCleanup(os.environ.__setitem__, "PATH", os.environ["PATH"])
        os.environ["PATH"] = f"{self.root}/bin:{os.environ['PATH']}"
        for path, text in {
            "Lib.lean": "import Lib.A\n",
            "Lib/A.lean": "import Mathlib\n",
            "Lib/B.lean": "import Lib.A\n",
            "Lib/All.lean": f"-- {ci.GENERATED_MARKER}\nimport Lib.A\n",
            "Lib/Archive/Old.lean": "import Lib.A\n",
            "scripts/Lint.lean": "",
        }.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)

    def run_check(self, changed: list[str], lake: str, *options: str) -> tuple[int, str]:
        """Run on `changed` with a `lake` whose body sees its arguments."""
        (self.root / "bin").mkdir()
        script = self.root / "bin/lake"
        script.write_text(f'#!/bin/bash\necho "$@" >> calls\n{lake}\n')
        script.chmod(0o755)
        Path("changed").write_text("".join(f"{path}\n" for path in changed))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = ci.main(["--changed-files-from", "changed", "--log", "log", *options])
        return code, out.getvalue()

    def calls(self) -> list[str]:
        return Path("calls").read_text().splitlines()

    def test_selection(self) -> None:
        self.assertEqual(
            ci.select(self.root, ["Lib/B.lean", "Lib/A.lean", "Lib/All.lean", "Lib/Gone.lean",
                                  "Lib/Archive/Old.lean", "Lib.lean", "scripts/Lint.lean",
                                  "README.md"]),
            ["Lib/A.lean", "Lib/Archive/Old.lean", "Lib/B.lean"])

    def test_builds_once_then_elaborates_each_file(self) -> None:
        code, _ = self.run_check(["Lib/A.lean", "Lib/B.lean", "Lib/Archive/Old.lean"],
                                 "echo 'Built Lib.A (1s)'")
        self.assertEqual(code, 0)
        self.assertEqual(self.calls()[0], "build Lib.A Lib.Archive.Old Lib.B")
        self.assertEqual(sorted(call.split()[-1] for call in self.calls()[1:]),
                         ["Lib/A.lean", "Lib/B.lean"])
        self.assertIn("-DwarningAsError=true", self.calls()[1])
        self.assertEqual(Path("log").read_text(), "Built Lib.A (1s)\n")

    def test_no_module_runs_nothing(self) -> None:
        self.assertEqual(self.run_check(["README.md"], "")[0], 0)
        self.assertFalse(Path("calls").exists())

    def test_build_failure_fails_without_strict_checks(self) -> None:
        self.assertEqual(self.run_check(["Lib/A.lean"], "exit 3")[0], 3)
        self.assertEqual(len(self.calls()), 1)

    def test_strict_failure_fails_and_names_the_file(self) -> None:
        code, out = self.run_check(["Lib/A.lean", "Lib/B.lean"],
                                   '[[ "$1" = build || "$*" = *Lib/A.lean ]]')
        self.assertEqual(code, 1)
        self.assertIn("::error file=Lib/B.lean::", out)
        self.assertNotIn("::error file=Lib/A.lean::", out)

    def test_budget_stops_the_build_and_its_children_with_a_warning(self) -> None:
        start = time.monotonic()
        code, out = self.run_check(["Lib/A.lean"], "bash -c 'trap \"\" TERM; sleep 60'",
                                   "--budget", "1")
        self.assertLess(time.monotonic() - start, 20)
        self.assertEqual(code, 0)
        self.assertIn("::warning::The build stopped at its 1s budget", out)
        self.assertEqual(len(self.calls()), 1)

    def test_files_not_started_within_the_budget_are_reported(self) -> None:
        code, out = self.run_check(["Lib/A.lean", "Lib/B.lean"],
                                   '[[ "$1" = build ]] || sleep 2',
                                   "--budget", "1", "--jobs", "1")
        self.assertEqual(code, 0)
        self.assertIn("::warning::1 of 2 changed files were not elaborated strictly", out)


if __name__ == "__main__":
    unittest.main()
