r"""plasTeX side of ``tnmath.sty``: formulas with tensor networks, in the language of tenkz 2.

The formulas that follow a ``tntensors`` are one document with a page for each ``tnmath``, as in
print.  LuaLaTeX sets it, draws the networks and checks the steps of the proofs; every page becomes
an SVG.  The names of the files are a hash of the document and of everything that sets it, so an
unchanged document is not set again.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
from functools import lru_cache
from html import escape
from pathlib import Path

from plasTeX import VerbatimEnvironment

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tenkz_pic  # noqa: E402

SOURCE = Path(__file__).resolve().parents[1]
FOLDER = SOURCE / ".tenkz_svg_cache"
TOOLS = ("lualatex", "pdftocairo")


def tenkz() -> Path:
    return tenkz_pic.tenkz_tex().parents[1] / "v2" / "tex"


@lru_cache(maxsize=1)
def setting() -> bytes:
    """A hash of the files that decide how a document looks."""
    digest = hashlib.sha256()
    for file in [SOURCE / "macros/common.tex", SOURCE / "tnmath-document.tex", *sorted(tenkz().rglob("*.*"))]:
        digest.update(file.read_bytes())
    return digest.digest()


class Document:
    """The formulas of one ``tntensors``."""

    def __init__(self, tensors: str) -> None:
        self.tensors = tensors
        self.formulas: list[str] = []

    @property
    def text(self) -> str:
        pages = "\n".join(rf"\begin{{tnmath}}{f}\end{{tnmath}}" for f in self.formulas)
        return "\n".join([r"\input{tnmath-document}", self.tensors, r"\begin{document}", pages, r"\end{document}", ""])

    @property
    def name(self) -> str:
        return "tnmath-" + hashlib.sha256(setting() + self.text.encode()).hexdigest()[:16]

    def pages(self, folder: Path) -> list[Path]:
        """The SVG files of the formulas in this folder; they are made if one is missing."""
        files = [folder / f"{self.name}-{k}.svg" for k in range(1, len(self.formulas) + 1)]
        if not all(file.is_file() for file in files):
            folder.mkdir(parents=True, exist_ok=True)
            pdf = self.typeset()
            for k, file in enumerate(files, 1):
                run("pdftocairo", "-svg", "-f", str(k), "-l", str(k), str(pdf), str(file))
        return files

    def typeset(self) -> Path:
        FOLDER.mkdir(parents=True, exist_ok=True)
        source = FOLDER / f"{self.name}.tex"
        source.write_text(self.text, encoding="utf-8")
        for _ in range(2):  # the second time the numbers of the equations are known
            run("lualatex", "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={FOLDER}", str(source))
        log = source.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
        for sign, what in (("Package tenkz2 Warning", "a step of a proof does not follow"),
                           ("Overfull \\hbox", "a formula is wider than the text")):
            if sign in log:
                raise RuntimeError(f"{what}, see {source.with_suffix('.log')}")
        return source.with_suffix(".pdf")


def run(*command: str) -> None:
    inputs = os.pathsep.join([str(SOURCE), f"{tenkz()}//", os.environ.get("TEXINPUTS", "")])
    done = subprocess.run(command, cwd=SOURCE, env={**os.environ, "TEXINPUTS": inputs}, text=True, timeout=300,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    if done.returncode:
        raise RuntimeError(f"{' '.join(command)} failed:\n{done.stdout[-3000:]}")


class Verbatim(VerbatimEnvironment):
    """An environment that is not read by plasTeX; ``read`` gets its text."""

    def invoke(self, tex):
        tokens = super().invoke(tex)
        if tokens:  # nothing at the end of the environment, and itself before its text at the beginning
            self.read("".join(tokens[1:]))
        return tokens


class tntensors(Verbatim):
    """The tensors of the formulas that follow."""

    templateName = "TnTensors"

    def read(self, text: str) -> None:
        self.ownerDocument.userdata["tnmath"] = Document(text)


class tnmath(Verbatim):
    """A display or a proof."""

    templateName = "TnMath"

    def read(self, text: str) -> None:
        self.document = self.ownerDocument.userdata.setdefault("tnmath", Document(""))
        self.document.formulas.append(text)
        self.page = len(self.document.formulas)

    @property
    def html(self) -> str:
        if not all(shutil.which(tool) for tool in TOOLS):
            needs = f"{tenkz_pic.MISSING_SVG_SENTINEL}: install {' and '.join(TOOLS)}"
            return f'<span class="tenkz-svg-missing">{needs}</span>'
        output = tenkz_pic._output_dir(self.ownerDocument)
        file = self.document.pages(output / tenkz_pic._SVG_SUBDIR)[self.page - 1]
        source = tenkz_pic._svg_src(self, file, output)
        formula = self.document.formulas[self.page - 1]
        return f'<img src="{escape(source, quote=True)}" alt="{escape(formula.strip(), quote=True)}">'
