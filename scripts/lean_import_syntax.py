"""Read the import header of a Lean module."""

from __future__ import annotations

import re

SEGMENT = r"(?:[^\W\d][\w']*|«[^»\n]+»)"
MODULE_NAME = rf"{SEGMENT}(?:\.{SEGMENT})*"
TOKEN_RE = re.compile(rf"{MODULE_NAME}(?![\w'.«])|\S+")
MODULE_RE = re.compile(MODULE_NAME)
BLANK_RE = re.compile(r"(?:\s+|--[^\n]*)+")
BLOCK_COMMENT_RE = re.compile(r"/-|-/")


def _next_token(source: str, index: int) -> tuple[str, int]:
    """Return the token after ``index``, skipping comments, and the position behind it.

    The token is empty at the end of the source.
    """
    while True:
        if blank := BLANK_RE.match(source, index):
            index = blank.end()
        if not source.startswith("/-", index):
            break
        depth = 0
        while True:
            delimiter = BLOCK_COMMENT_RE.search(source, index)
            if delimiter is None:
                raise ValueError("unterminated block comment")
            index = delimiter.end()
            depth += 1 if delimiter.group() == "/-" else -1
            if depth == 0:
                break
    token = TOKEN_RE.match(source, index)
    return (token.group(), token.end()) if token else ("", index)


def read_header(source: str) -> tuple[tuple[str, ...], str]:
    """Return the modules a Lean source imports and the first token after its header.

    The second value is empty exactly when nothing follows the imports.  Only the
    header is read, so commands and strings of the body never count as imports.
    """
    imports: list[str] = []
    token, index = _next_token(source, 0)
    while token in ("module", "prelude"):
        token, index = _next_token(source, index)
    while token:
        first = token
        while token in ("public", "meta"):
            token, index = _next_token(source, index)
        if token != "import":
            return tuple(imports), first
        token, index = _next_token(source, index)
        if token == "all":
            token, index = _next_token(source, index)
        if MODULE_RE.fullmatch(token) is None:
            return tuple(imports), token or "import"
        imports.append(token.replace("«", "").replace("»", ""))
        token, index = _next_token(source, index)
    return tuple(imports), ""


def pure_import_modules(source: str) -> tuple[list[str], str | None]:
    """Return modules in a nonempty import-only source, or its rejection reason."""
    try:
        imports, rest = read_header(source)
    except ValueError as error:
        return [], str(error)
    if rest:
        return [], f"contains non-import Lean code after comments are removed ({rest!r})"
    if not imports:
        return [], "file contains no import commands"
    return list(imports), None
