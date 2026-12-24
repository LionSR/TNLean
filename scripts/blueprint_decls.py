#!/usr/bin/env python3
"""Check the Lean declarations that the blueprint, the paper-gap notes and the glossary cite.

With ``--write FILE`` the cited names go to FILE, for ``lake exe checkdecls FILE``: the
nightly run checks them against the compiled library. Without it, each name's last component
must occur as an identifier in the code of TNLean or QICLean. This takes seconds, needs
no build, and catches the usual mistake: a declaration renamed without its citations.
It also finds three slips that stop the nightly build of the blueprint: a blank line inside
``\\lean{...}`` or ``\\uses{...}``, a cycle of ``\\uses``, and a repeated bibliography key.
"""

import re
import sys
from collections import Counter
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
QICLEAN = ROOT / ".lake/packages/qiclean/QICLean"
COMMENT = re.compile(r"(?<!\\)%.*\n?\s*")
LEAN_COMMENT = re.compile(r"/-(?:[^-]|-(?!/))*-/|--[^\n]*")
NAME = re.compile(r"[\w.'!?«»†]+")
IDENTIFIER = re.compile(r"[\w'!?†]+")
# Declarations of Mathlib, which the source check does not read.
MATHLIB = {"groupCohomology.d₁₂_comp_d₂₃", "MulAction.orbitEquivQuotientStabilizer"}
# The statements, proofs and labels that make up the dependency graph.
GRAPH = re.compile(r"\\(begin|end)\{(definition|lemma|proposition|theorem|corollary|proof)\}"
                   r"|\\(label|uses|proves)\s*\{([^{}]*)\}")
# Placeholders that document the macro.
PLACEHOLDERS = {"policy.tex": "someDeclaration", "template.tex": "modelCorrected"}


def tex_names(macro: str, *patterns: str) -> dict[str, list[str]]:
    r"""The names in ``\macro{A, B (x := y)}``, each with the files that cite it."""
    names = {}
    for path in sorted(path for pattern in patterns for path in ROOT.glob(pattern)):
        text = COMMENT.sub("", path.read_text(encoding="utf-8"))
        for payload in re.findall(rf"\\{macro}\s*\{{((?:[^{{}}]|\{{[^{{}}]*\}})*)\}}", text):
            for item in re.split(r",(?![^(\[{]*[)\]}])", payload.replace("\\_", "_")):
                name = NAME.match(item.strip(" \n`$"))
                if name and name[0] != PLACEHOLDERS.get(path.name):
                    names.setdefault(name[0].strip("."), []).append(path.name)
    return names


def glossary_names() -> dict[str, list[str]]:
    """The qualified names in backticks that are not modules, files or namespaces."""
    text = re.sub(r"```.*?```", "", (ROOT / "docs/glossary.md").read_text(encoding="utf-8"),
                  flags=re.S)
    roots = [ROOT, *(ROOT / ".lake/packages").glob("*")]
    names = {}
    for name in re.findall(r"(?<!namespace )(?<!namespaces )(?<!`)`([A-Z][\w'!?†]+\.[\w.'!?†]+)"
                           r"(?=[` ])", text):
        path = Path(*name.split("."))
        is_module = any((root / path).is_dir() or (root / path).with_suffix(".lean").is_file()
                        for root in roots)
        if not is_module and not re.search(r"\.(lean|md|tex|py|sh|toml|json|yml)$", name):
            names[name] = ["glossary.md"]
    return names


def uses_cycle() -> list[str]:
    r"""A cycle among the entries of the blueprint, where a proof counts for its statement."""
    entries, uses = {}, []
    for path in sorted((ROOT / "blueprint/src").glob("**/*.tex")):
        statement, inside = None, ""
        for mark, kind, macro, payload in GRAPH.findall(COMMENT.sub("", path.read_text("utf-8"))):
            if mark:
                inside = kind if mark == "begin" else ""
                if inside not in ("", "proof"):
                    statement = []  # the labels of this entry
            elif macro == "label" and inside not in ("", "proof"):
                statement.append(payload)
                entries[payload] = statement
            elif macro == "proves":
                statement = entries.get(payload, [payload])
            elif macro == "uses" and inside and statement is not None:
                uses.append((statement, re.split(r"\s*,\s*", payload.strip())))
    graph = {}
    for statement, labels in uses:
        if statement:
            graph.setdefault(statement[0], set()).update(
                entries[label][0] for label in labels if label in entries)
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as error:
        return ["cycle of \\uses: " + " -> ".join(error.args[1])]
    return []


def build_stoppers() -> list[str]:
    """Blank lines in macro arguments, cycles of citations and repeated bibliography keys."""
    problems = uses_cycle()
    for path in sorted((ROOT / "blueprint/src").glob("**/*.tex")):
        text = path.read_text(encoding="utf-8")
        for match in re.finditer(r"\\(?:lean|uses)\s*\{[^{}]*?\n[ \t]*\n", text):
            line = text.count("\n", 0, match.end())
            problems.append(f"{path.name}:{line} has a blank line inside a macro argument")
    for path in (ROOT / "blueprint/src/references.bib", ROOT / "docs/paper-gaps/references.bib"):
        keys = re.findall(r"^@\w+\{\s*([^,\s]+)\s*,", path.read_text(encoding="utf-8"), re.M)
        count = Counter(key.lower() for key in keys)
        problems += [f"{path.relative_to(ROOT)} defines {key} {n} times"
                     for key, n in count.items() if n > 1]
    return problems


def identifiers(directory: Path) -> set[str]:
    return {word for path in directory.rglob("*.lean")
            for word in IDENTIFIER.findall(LEAN_COMMENT.sub(" ", path.read_text(encoding="utf-8")))}


def main() -> int:
    tagged = tex_names("lean", "blueprint/src/chapter/**/*.tex", "blueprint/src/appendix/**/*.tex")
    cited = tagged | tex_names("leanid", "docs/paper-gaps/*.tex") | glossary_names()
    if sys.argv[1:2] == ["--write"]:
        Path(sys.argv[2]).write_text("".join(f"{name}\n" for name in sorted(cited)), "utf-8")
        return 0
    if not QICLEAN.is_dir():
        sys.exit(f"{QICLEAN} is missing; fetch the dependencies with `lake exe cache get`")
    known = identifiers(ROOT / "TNLean") | identifiers(QICLEAN)
    problems = [f"{files[0]} cites {name}, which no Lean source declares"
                for name, files in cited.items()
                if name.split(".")[-1].strip("«»") not in known and name not in MATHLIB]
    # One blueprint entry owns a declaration; the others refer to that entry by \uses.
    problems += [f"{' and '.join(files)} both tag {name}"
                 for name, files in tagged.items() if len(files) > 1]
    problems += build_stoppers()
    for problem in problems:
        print(f"::error::{problem}")
    print(f"{len(cited)} cited declarations, {len(problems)} problems")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
