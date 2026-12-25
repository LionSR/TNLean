#!/usr/bin/env python3
"""check_pictures.py [FILE ...] : the formulas with tensor networks in the blueprint and the text around them.

A  tnmath  is a document of its own: what the text cites is not known in it, and its labels are not known in the text.
Within another one it would take a page too many, and every later formula of its  tntensors  would be a wrong one.
"""
import pathlib
import re
import sys

CHAPTERS = pathlib.Path(__file__).resolve().parents[2] / "blueprint" / "src" / "chapter"
FORMULA = re.compile(r"\\begin\{tnmath\}(.*?)\\end\{tnmath\}", re.S)
LABEL = re.compile(r"\\label\{([^}]*)\}")
CITED = re.compile(r"\\(?:eq|c|C)?ref\{([^}]*)\}")


def remarks(text):
    """What is wrong in a chapter:  (line, message)"""
    def line(at):
        return text.count("\n", 0, at) + 1
    text = re.sub(r"(?<!\\)%.*", lambda m: " " * len(m[0]), text)
    formulas = list(FORMULA.finditer(text))
    labels = {label for m in formulas for label in LABEL.findall(m[1])}
    cited = {label for m in formulas for label in CITED.findall(m[1])}
    around = FORMULA.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)
    for m in formulas:
        if r"\begin{tnmath}" in m[1]:
            yield line(m.start()), "a tnmath within a tnmath"
    for m in CITED.finditer(around):
        if m[1] in labels:
            yield line(m.start()), f"the text cites {m[1]}, a label within a tnmath"
    for label in sorted(cited - labels):
        yield 0, f"a tnmath cites {label}, which is not a label of one"
    for label in sorted(labels - cited):
        yield 0, f"nobody cites {label} : without a number the formula is easier to read"


def main():
    files = [pathlib.Path(f) for f in sys.argv[1:]] or sorted(CHAPTERS.glob("*.tex"))
    wrong = 0
    for file in files:
        for line, message in remarks(file.read_text(encoding="utf-8")):
            print(f"{file.name}:{line}: {message}")
            wrong += 1
    print(f"{len(files)} files, {wrong} remarks")
    return wrong > 0


if __name__ == "__main__":
    sys.exit(main())
