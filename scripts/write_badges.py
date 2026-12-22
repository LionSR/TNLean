#!/usr/bin/env python3
"""Write the Shields.io endpoint files of the README badges: ``write_badges.py OUTPUT_DIR``."""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "TNLean"
INNER_COMMENT = re.compile(r"/-(?:(?!/-|-/).)*-/", re.S)
STATEMENT = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|definition)\}")


def lean_code(text: str) -> str:
    """Lean source without comments (nested ones included) and strings."""
    count = 1
    while count:
        text, count = INNER_COMMENT.subn(" ", text)
    return re.sub(r'--.*|"(?:\\.|[^"\\])*"', " ", text)


def count_word(word: str) -> int:
    total = 0
    for path in (ROOT / LIBRARY).rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        if "Archive" not in path.parts and word in text:
            total += len(re.findall(rf"(?<![\w']){word}(?![\w'])", lean_code(text)))
    return total


def blueprint_counts() -> tuple[int, int]:
    r"""Statements with a ``\lean`` tag but no ``\leanok``, and those not fully proved."""
    untagged = unproved = 0
    source = ROOT / "blueprint/src"
    for path in [*source.glob("chapter/**/*.tex"), *source.glob("appendix/**/*.tex")]:
        text = path.read_text(encoding="utf-8")
        statements = list(STATEMENT.finditer(text))
        ends = [statement.start() for statement in statements[1:]] + [len(text)]
        for statement, end in zip(statements, ends):
            body, _, proof = text[statement.start():end].partition(r"\begin{proof}")
            if r"\lean{" in body:
                untagged += r"\leanok" not in body
                unproved += not (r"\leanok" in body
                                 and (statement[1] == "definition" or r"\leanok" in proof))
    return untagged, unproved


def main() -> None:
    output = Path(sys.argv[1])
    output.mkdir(parents=True, exist_ok=True)

    def badge(name: str, label: str, message: object, color: str) -> None:
        payload = {"schemaVersion": 1, "label": label, "message": str(message), "color": color}
        (output / f"{name}.json").write_text(json.dumps(payload) + "\n", encoding="utf-8")

    def count(name: str, label: str, number: int) -> None:
        badge(name, label, number, "orange" if number else "brightgreen")

    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    mathlib = next(package for package in packages if package["name"] == "mathlib")
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    untagged, unproved = blueprint_counts()
    count("sorries", "sorries", count_word("sorry"))
    count("axioms", "axioms", count_word("axiom"))
    count("blueprint_no_leanok", r"blueprint: no \leanok", untagged)
    count("blueprint_not_ready", "blueprint: not ready", unproved)
    badge("lean", "Lean", toolchain.rpartition(":")[2], "blue")
    badge("mathlib", "Mathlib", mathlib["inputRev"], "blue")


if __name__ == "__main__":
    main()
