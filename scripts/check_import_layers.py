#!/usr/bin/env python3
"""Reject imports that point upward between the layers of TNLean.

The layers are listed in ``LAYERS``, from the bottom up; ``ALLOWED`` says which
layers each may import.  The layers below the tensor networks are described in
``docs/many_body_circuit_architecture.md``, those of the tensor networks in
``docs/library_layers.md``.

Imports are read after Lean comments are removed, so a commented-out import
is not a dependency and a trailing comment does not hide one.  An import-only
module (an aggregator) is not checked itself, but a module that imports it is
checked against everything the aggregator re-exports.

Inside some directories the subdirectories are ordered as well
(``SUBDIRECTORY_ORDERS``): a module may import a module of its own or of an earlier
subdirectory of the same directory, never one of a later subdirectory.  Such an
import counts as a violation like an upward import between layers, and every
subdirectory of an ordered directory must be listed in its order.

Two further rules cover every module of ``TNLean``, with the same reading of
imports and the same treatment of aggregators.

Two directories must not import each other.  The directory of a module is its
first two path components below ``TNLean/MPS`` and ``TNLean/PEPS`` and its first
component elsewhere; a module directly below ``TNLean/`` belongs to no directory.

A module outside every ``Examples`` directory must not import one inside: a
worked example is not a prerequisite of the theory it illustrates.
"""

from __future__ import annotations

import argparse
import subprocess
from collections.abc import Mapping
from pathlib import Path

from lean_import_syntax import read_header

PRODUCTION_ROOT = "TNLean/"
ARCHIVE_ROOT = "TNLean/Archive/"

# Layer name and the module-name prefixes it owns, from the bottom up.  A module
# belongs to the first layer that claims it.  These are the layers below the
# tensor networks; the tensor-network layers that follow are named for the object
# their statements are about (``docs/library_layers.md``), and the lowest of them,
# ``Network``, holds contractions of tensors on multigraphs and on parties that
# both ``MPS`` and ``PEPS`` import.
LOWER_LAYERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("algebra", ("TNLean.Algebra", "TNLean.Tactic")),
    ("circuit", ("TNLean.Circuit",)),
    ("cellular", ("TNLean.QCA", "TNLean.QICLeanInterface")),
)
TENSOR_NETWORK_LAYERS: tuple[str, ...] = (
    "Network",
    "MPS/Tensor",
    "MPS/Transfer",
    "MPS/Operator",
    "MPS/CanonicalForm",
    "MPS/FundamentalTheorem",
    "MPS/ParentHamiltonian",
    "MPS/Symmetry",
    "MPS/MPDO",
    "MPS/MPU",
    "MPS/Preparation",
    "MPS/AreaLaw",
    "MPS/RFP",
    "MPS/Examples",
    "PEPS/Graph",
    "PEPS/Tensor",
    "PEPS/Injectivity",
    "PEPS/FundamentalTheorem",
    "PEPS/ParentHamiltonian",
    "PEPS/AreaLaw",
    "PEPS/Approximation",
    "PEPS/Examples",
)
LAYERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    *LOWER_LAYERS,
    *((name, ("TNLean." + name.replace("/", "."),)) for name in TENSOR_NETWORK_LAYERS),
)

# The tensor-network layers each tensor-network layer may import directly; the
# relation is closed transitively below, and each of them may import every lower
# layer.
DIRECTLY_BELOW: dict[str, tuple[str, ...]] = {
    "Network": (),
    "MPS/Tensor": ("Network",),
    "MPS/Transfer": ("MPS/Tensor",),
    "MPS/Operator": ("MPS/Transfer",),
    "MPS/CanonicalForm": ("MPS/Operator",),
    "MPS/FundamentalTheorem": ("MPS/CanonicalForm",),
    "MPS/ParentHamiltonian": ("MPS/FundamentalTheorem",),
    "MPS/Symmetry": ("MPS/ParentHamiltonian",),
    "MPS/MPDO": ("MPS/ParentHamiltonian",),
    "MPS/MPU": ("MPS/ParentHamiltonian",),
    "MPS/Preparation": ("MPS/ParentHamiltonian",),
    "MPS/AreaLaw": ("MPS/ParentHamiltonian",),
    "MPS/RFP": ("MPS/ParentHamiltonian",),
    "MPS/Examples": (
        "MPS/Symmetry",
        "MPS/MPDO",
        "MPS/MPU",
        "MPS/Preparation",
        "MPS/AreaLaw",
        "MPS/RFP",
    ),
    "PEPS/Graph": ("Network",),
    "PEPS/Tensor": ("PEPS/Graph", "MPS/ParentHamiltonian"),
    "PEPS/Injectivity": ("PEPS/Tensor",),
    "PEPS/FundamentalTheorem": ("PEPS/Injectivity",),
    "PEPS/ParentHamiltonian": ("PEPS/FundamentalTheorem",),
    "PEPS/AreaLaw": ("PEPS/ParentHamiltonian",),
    "PEPS/Approximation": ("PEPS/AreaLaw",),
    "PEPS/Examples": ("PEPS/Approximation", "MPS/Examples"),
}


def _below(layer: str) -> frozenset[str]:
    found: set[str] = set()
    for lower in DIRECTLY_BELOW[layer]:
        found |= {lower} | _below(lower)
    return frozenset(found)


# The layers each layer may import, besides itself.
ALLOWED: dict[str, frozenset[str]] = {
    "algebra": frozenset(),
    "circuit": frozenset({"algebra"}),
    "cellular": frozenset({"algebra", "circuit"}),
    **{
        layer: _below(layer) | frozenset(name for name, _ in LOWER_LAYERS)
        for layer in TENSOR_NETWORK_LAYERS
    },
}

# The subdirectories of a directory, from the bottom up, as the module name of the
# directory and the names of its subdirectories.  A module imports only modules of
# its own or an earlier subdirectory.  ``"."`` stands for the modules directly in
# the directory; when it is not listed, they come after every subdirectory.  The
# orders are described in ``docs/library_layers.md``.
SUBDIRECTORY_ORDERS: dict[str, tuple[str, ...]] = {
    "TNLean.QCA": (
        "StarSubalgebra",
        "LocalAlgebra",
        "QuasiLocal",
        "State",
        "Automorphism",
        "SupportAlgebra",
        "Margolus",
    ),
    "TNLean.PEPS.AreaLaw": (
        "Collar",
        "RegionalStates",
        "Polygons",
        "Operators",
        "Scanner",
        "CollarEntropy",
        "BirthRegions",
    ),
    "TNLean.PEPS.AreaLaw.Collar": (".", "Scales"),
    "TNLean.PEPS.AreaLaw.RegionalStates": ("Regions", "RegionalFilters"),
    "TNLean.PEPS.AreaLaw.Polygons": ("Squares", "Templates", "SafeRectangles"),
    "TNLean.PEPS.AreaLaw.Operators": (
        "Interactions",
        "Constraints",
        "ChannelWords",
        "FrustrationFree",
        "RestoringOperator",
    ),
    "TNLean.PEPS.AreaLaw.Scanner": ("Histories", "Statuses", "Rounds"),
    "TNLean.PEPS.AreaLaw.CollarEntropy": (
        "NormComparisons",
        "ChargePoints",
        "BoxExponent",
        "CollarInformation",
    ),
    "TNLean.PEPS.AreaLaw.BirthRegions": (
        "Layers",
        "Fans",
        "InitialRegions",
        "RepairStages",
        "Stars",
        "BirthTemplates",
        "FinalRegions",
    ),
}


# Top-level directories whose subdirectories count as directories of their own.
DEEP_ROOTS: frozenset[str] = frozenset({"MPS", "PEPS"})


def layer_of(module: str) -> str | None:
    """Return the layer that owns ``module``, or ``None`` if it is unconstrained."""
    for name, prefixes in LAYERS:
        for prefix in prefixes:
            if module == prefix or module.startswith(prefix + "."):
                return name
    return None


def resolved_imports(sources: Mapping[str, str]) -> dict[str, set[str]]:
    """Return the ``TNLean`` modules each module with declarations depends on.

    An import-only module (an aggregator) has no entry, and an imported
    aggregator is replaced by the modules it re-exports, through nested
    aggregators.
    """
    parsed = {}
    for module, source in sources.items():
        imports, rest = read_header(source)
        parsed[module] = imports, bool(imports) and not rest

    def reexports(module: str, seen: frozenset[str]) -> set[str]:
        imports, import_only = parsed.get(module, ((), False))
        if not import_only or module in seen:
            return {module}
        result: set[str] = set()
        for imported in imports:
            result |= reexports(imported, seen | {module})
        return result

    resolved: dict[str, set[str]] = {}
    for module, (imports, import_only) in parsed.items():
        if import_only:
            continue
        targets: set[str] = set()
        for imported in imports:
            if imported.startswith("TNLean."):
                targets |= reexports(imported, frozenset())
        resolved[module] = {target for target in targets if target.startswith("TNLean.")}
    return resolved


def subdirectory_position(directory: str, module: str) -> tuple[str, int | None] | None:
    """Return the subdirectory of ``directory`` holding ``module`` and its position.

    ``None`` means that ``module`` is not below ``directory``.  The subdirectory is
    ``"."`` for a module directly in ``directory``; its position is ``None`` when it
    is missing from the order.
    """
    if not module.startswith(directory + "."):
        return None
    parts = module[len(directory) + 1 :].split(".")
    name = parts[0] if len(parts) > 1 else "."
    order = SUBDIRECTORY_ORDERS[directory]
    if name in order:
        return name, order.index(name)
    return name, (len(order) if name == "." else None)


def violations(sources: Mapping[str, str]) -> set[str]:
    """Return every ``"A -> B"`` whose import points outside the allowed layers.

    This includes an import of a later subdirectory of a directory listed in
    ``SUBDIRECTORY_ORDERS``.  ``B`` is a module with declarations: an imported
    aggregator is replaced by the modules it re-exports, through nested aggregators.
    """
    found: set[str] = set()
    for module, targets in resolved_imports(sources).items():
        layer = layer_of(module)
        for target_module in targets:
            if layer is not None:
                target = layer_of(target_module)
                if target is None or (target != layer and target not in ALLOWED[layer]):
                    found.add(f"{module} -> {target_module}")
            for directory in SUBDIRECTORY_ORDERS:
                source_place = subdirectory_position(directory, module)
                target_place = subdirectory_position(directory, target_module)
                if source_place is None or target_place is None:
                    continue
                if None not in (source_place[1], target_place[1]) and (
                    target_place[1] > source_place[1]
                ):
                    found.add(f"{module} -> {target_module}")
    return found


def unordered_subdirectories(sources: Mapping[str, str]) -> set[str]:
    """Return the subdirectories of an ordered directory that its order omits."""
    return {
        f"{directory}.{place[0]}"
        for module in sources
        for directory in SUBDIRECTORY_ORDERS
        if (place := subdirectory_position(directory, module)) is not None
        and place[1] is None
    }


def directory_of(module: str) -> str | None:
    """Return the directory of a module, or ``None`` for one directly below ``TNLean/``.

    Directories are taken at depth two below the roots in ``DEEP_ROOTS`` and at
    depth one elsewhere.
    """
    parts = module.split(".")[1:-1]
    if not parts:
        return None
    depth = 2 if parts[0] in DEEP_ROOTS else 1
    return "/".join(parts[:depth])


def mutual_directories(sources: Mapping[str, str]) -> dict[str, tuple[str, str]]:
    """Return the pairs of directories that import each other.

    A key is ``"A <-> B"`` with ``A`` before ``B`` in sorted order.  Its value
    is one import from ``A`` into ``B`` and one from ``B`` into ``A``, each
    the first in sorted order, for the error message.
    """
    witness: dict[tuple[str, str], str] = {}
    for module, targets in sorted(resolved_imports(sources).items()):
        source_directory = directory_of(module)
        if source_directory is None:
            continue
        for target_module in sorted(targets):
            target_directory = directory_of(target_module)
            if target_directory is None or target_directory == source_directory:
                continue
            witness.setdefault(
                (source_directory, target_directory), f"{module} -> {target_module}"
            )
    return {
        f"{first} <-> {second}": (forward, witness[second, first])
        for (first, second), forward in witness.items()
        if first < second and (second, first) in witness
    }


def in_examples(module: str) -> bool:
    """Whether a module lies in a directory named ``Examples``."""
    return "Examples" in module.split(".")[1:-1]


def examples_imports(sources: Mapping[str, str]) -> set[str]:
    """Return every ``"A -> B"`` with ``B`` inside an ``Examples`` directory and ``A`` outside."""
    return {
        f"{module} -> {target}"
        for module, targets in resolved_imports(sources).items()
        if not in_examples(module)
        for target in targets
        if in_examples(target)
    }


def tracked_sources(root: Path) -> dict[str, str]:
    """Read the Git-tracked, non-archive Lean modules below ``TNLean/``.

    A module that Git still lists but that is deleted in the working tree (removed but
    not yet committed) is absent: the checks see the tree as it is on disk."""
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", "TNLean"],
        check=True,
        stdout=subprocess.PIPE,
    )
    sources: dict[str, str] = {}
    for path in result.stdout.decode("utf-8").split("\0"):
        if not path.startswith(PRODUCTION_ROOT) or path.startswith(ARCHIVE_ROOT):
            continue
        if not path.endswith(".lean"):
            continue
        file = root / path
        if not file.is_file():
            continue
        module = path[: -len(".lean")].replace("/", ".")
        sources[module] = file.read_text(encoding="utf-8")
    return sources


def policy_errors(sources: Mapping[str, str]) -> list[str]:
    """Return one message for each violated rule; an empty list means the tree passes."""
    errors = [
        f"Import points outside the allowed layers: {entry}"
        for entry in sorted(violations(sources))
    ]
    errors += [
        f"Directories import each other: {pair} (by {forward} and {backward})"
        for pair, (forward, backward) in sorted(mutual_directories(sources).items())
    ]
    errors += [
        f"Module outside Examples imports a worked example: {entry}"
        for entry in sorted(examples_imports(sources))
    ]
    errors += [
        f"Subdirectory missing from its order in SUBDIRECTORY_ORDERS: {name}"
        for name in sorted(unordered_subdirectories(sources))
    ]
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path("."))
    args = parser.parse_args()
    errors = policy_errors(tracked_sources(args.root.resolve()))
    for message in errors:
        print(f"::error title=Import layer policy::{message}")
    if errors:
        print(
            "Move the shared declaration to a module both sides may import; see "
            "docs/many_body_circuit_architecture.md and docs/library_layers.md."
        )
        return 1
    print("Import layers respected.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
