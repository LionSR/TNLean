#!/usr/bin/env python3
"""Check the import graph of the library (docs/import_structure.md).

1. A module imports only its own layer and the layers below it.
2. The subdirectories of a directory do not import each other in a cycle.
3. A module outside every ``Examples`` directory imports none inside one.
"""

import re
import sys
from collections import defaultdict
from functools import cache
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

LIBRARY = "TNLean"
# Each layer, from the bottom up, with the layers directly below it.
BELOW = {
    "Tactic": "",
    "Algebra": "Tactic",
    "QICLeanInterface": "Algebra",
    "QCA": "QICLeanInterface",
    "Network": "QCA",
    "MPS.Tensor": "Network",
    "MPS.Transfer": "MPS.Tensor",
    "MPS.Operator": "MPS.Transfer",
    "MPS.CanonicalForm": "MPS.Operator",
    "MPS.FundamentalTheorem": "MPS.CanonicalForm",
    "MPS.ParentHamiltonian": "MPS.FundamentalTheorem",
    "MPS.Symmetry": "MPS.ParentHamiltonian",
    "MPS.MPDO": "MPS.ParentHamiltonian",
    "MPS.MPU": "MPS.ParentHamiltonian",
    "MPS.Preparation": "MPS.ParentHamiltonian",
    "MPS.AreaLaw": "MPS.ParentHamiltonian",
    "MPS.RFP": "MPS.ParentHamiltonian",
    "MPS.Examples": "MPS.Symmetry MPS.MPDO MPS.MPU MPS.Preparation MPS.AreaLaw MPS.RFP",
    "PEPS.Graph": "Network",
    "PEPS.Tensor": "PEPS.Graph MPS.ParentHamiltonian",
    "PEPS.Injectivity": "PEPS.Tensor",
    "PEPS.FundamentalTheorem": "PEPS.Injectivity",
    "PEPS.ParentHamiltonian": "PEPS.FundamentalTheorem",
    "PEPS.AreaLaw": "PEPS.ParentHamiltonian",
    "PEPS.Approximation": "PEPS.AreaLaw",
    "PEPS.Examples": "PEPS.Approximation MPS.Examples",
}
# Directories whose subdirectories still import each other in a cycle. Shrink this list;
# do not extend it.
CYCLIC = {
    "MPS.AreaLaw.LowEnergyAlgorithm", "MPS.CanonicalForm", "MPS.MPDO", "MPS.MPU",
    "MPS.Operator", "MPS.ParentHamiltonian", "MPS.Preparation", "MPS.Symmetry.MPOSymmetry",
    "PEPS.FundamentalTheorem", "PEPS.Graph", "PEPS.Injectivity", "PEPS.ParentHamiltonian",
}

IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", re.M)


def read_imports(root: Path) -> dict[str, list[str]]:
    """The modules of the library each module imports, named without the library prefix."""
    graph = {}
    for path in sorted((root / LIBRARY).rglob("*.lean")):
        parts = path.relative_to(root / LIBRARY).with_suffix("").parts
        if parts[0] != "Archive":
            header = path.read_text(encoding="utf-8").split("\n/-!", 1)[0]
            graph[".".join(parts)] = [
                name.removeprefix(LIBRARY + ".") for name in IMPORT.findall(header)
                if name.startswith(LIBRARY + ".")]
    return graph


@cache
def below(layer: str) -> frozenset[str]:
    direct = BELOW[layer].split()
    return frozenset(direct).union(*map(below, direct))


def layer_of(module: str) -> str | None:
    """The longest entry of ``BELOW`` that contains the module."""
    return max((layer for layer in BELOW if (module + ".").startswith(layer + ".")),
               key=len, default=None)


def violations(graph: dict[str, list[str]]) -> list[str]:
    found = []
    siblings: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    for module, targets in graph.items():
        source, layer = module.split("."), layer_of(module)
        if layer is None:
            found.append(f"{module} belongs to no layer; add its directory to BELOW")
            continue
        for target in targets:
            other = layer_of(target)
            if other != layer and other not in below(layer):
                found.append(f"{module} ({layer}) imports {target} ({other}), not a layer below")
            path = target.split(".")
            if "Examples" in path[:-1] and "Examples" not in source[:-1]:
                found.append(f"{module} imports the worked example {target}")
            # The first component where the two paths differ, if both are directories there.
            depth = next((i for i, (a, b) in enumerate(zip(source, path)) if a != b), None)
            if depth is not None and depth < min(len(source), len(path)) - 1:
                siblings[".".join(source[:depth])][source[depth]].add(path[depth])
    for directory, imports in siblings.items():
        if directory not in CYCLIC:
            try:
                TopologicalSorter(imports).prepare()
            except CycleError as error:
                found.append(f"Subdirectories of {directory or LIBRARY} import each other in a "
                             f"cycle: {' <- '.join(error.args[1])}")
    return found


if __name__ == "__main__":
    imports = read_imports(Path(__file__).resolve().parents[1])
    problems = violations(imports)
    for problem in problems:
        print(f"::error::{problem} (docs/import_structure.md)")
    print(f"{len(imports)} modules, {len(problems)} import violations")
    sys.exit(bool(problems))
