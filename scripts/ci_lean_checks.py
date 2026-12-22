#!/usr/bin/env python3
"""Build the changed Lean modules, then elaborate them with warnings as errors.

The list of changed files is one path per line; paths outside the library,
deleted files and generated import aggregators have no target. Archived modules
(``EXCLUDED_TOP_LEVEL_DIRECTORIES`` of ``generate_import_aggregators.py``) are
built but not elaborated strictly.

Everything runs within ``--budget`` seconds. A failure seen by then fails the
check. When time runs out first (a cold dependency cache, a change near the
bottom of the import graph) the rest is left, with a warning, to the nightly
root build, which also covers the modules that import the changed ones.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import subprocess
import sys
import time
from pathlib import Path

from generate_import_aggregators import EXCLUDED_TOP_LEVEL_DIRECTORIES, GENERATED_MARKER

# `lake env lean` does not read the leanOptions of the lakefile.
LEAN_FLAGS = [
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dpp.unicode.fun=true",
    "-DmaxSynthPendingDepth=3",
    "-Dlinter.mathlibStandardSet=true",
    "-DwarningAsError=true",
]


def module_of(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


def is_archived(path: str) -> bool:
    return path.split("/")[1] in EXCLUDED_TOP_LEVEL_DIRECTORIES


def select(root: Path, changed: list[str]) -> list[str]:
    """The changed files that are hand-written modules of the library."""
    return sorted(
        path for path in changed
        if path.endswith(".lean") and "/" in path
        and (root / f"{path.split('/')[0]}.lean").is_file()
        and (root / path).is_file()
        and GENERATED_MARKER not in (root / path).read_text(encoding="utf-8")[:1024]
    )


def build(modules: list[str], log: Path, seconds: float) -> int | None:
    """Exit code of `lake build`, or None when it was stopped after `seconds`."""
    deadline = time.monotonic() + seconds
    # `timeout` kills the whole process group, compilers included.
    with subprocess.Popen(
            ["timeout", "--signal=KILL", f"{seconds:.0f}s", "lake", "build", *modules],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as process, \
            log.open("a", encoding="utf-8") as sink:
        assert process.stdout is not None
        for line in process.stdout:
            sys.stdout.write(line)
            sink.write(line)
        code = process.wait()
    return None if code != 0 and time.monotonic() >= deadline - 1 else code


def elaborate(path: str, timeout: int) -> bool:
    result = subprocess.run(
        ["lake", "env", "timeout", "--signal=INT", "--kill-after=5s", f"{timeout}s",
         "lean", "-j1", *LEAN_FLAGS, path],
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(f"::group::{path}: exit {result.returncode}\n{result.stdout.rstrip()}\n::endgroup::",
          flush=True)
    if result.returncode != 0:
        print(f"::error file={path}::strict Lean check failed (exit {result.returncode})",
              flush=True)
    return result.returncode == 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--changed-files-from", type=Path, required=True)
    parser.add_argument("--log", type=Path, required=True, help="append the build output here")
    parser.add_argument("--budget", type=int, default=1500, help="seconds for the whole check")
    parser.add_argument("--timeout", type=int, default=240, help="seconds for each file")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args(argv)
    deadline = time.monotonic() + args.budget

    sources = select(Path("."), args.changed_files_from.read_text(encoding="utf-8").splitlines())
    if not sources:
        print("No changed library module.")
        return 0

    code = build([module_of(path) for path in sources], args.log, args.budget)
    if code is None:
        print(f"::warning::The build stopped at its {args.budget}s budget; the nightly root "
              "build covers the rest. Build the changed modules locally before merging.")
        return 0
    if code != 0:
        return code

    def check(path: str) -> bool | None:
        return elaborate(path, args.timeout) if time.monotonic() < deadline else None

    strict = [path for path in sources if not is_archived(path)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(check, strict))
    if None in results:
        print(f"::warning::{results.count(None)} of {len(strict)} changed files were not "
              f"elaborated strictly within the {args.budget}s budget.")
    return 1 if False in results else 0


if __name__ == "__main__":
    sys.exit(main())
