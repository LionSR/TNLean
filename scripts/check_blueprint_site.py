#!/usr/bin/env python3
"""Check the built blueprint as a reader meets it: ``check_blueprint_site.py [WEB_ROOT]``.

A web build can exit zero and still produce an unusable page. This opens every page in a
browser and fails on formulas that MathJax rejects, LaTeX or bookkeeping commands left in
the text, references printed as ``??``, missing pictures, dependency graphs that were not
drawn, and pages that scroll sideways at the width of a phone or a desktop.
"""

import asyncio
import functools
import http.server
import re
import sys
import threading
from pathlib import Path

from playwright.async_api import Browser, async_playwright

WIDTHS = (360, 1440)
TIMEOUT = 300_000  # milliseconds; the largest chapters and graphs need minutes
RENDERER_LEAK = re.compile(r'="[^"]*(?:<plasTeX|object at 0x)[^"]*"|<a\b[^>]*\shref=""[^>]*>\s*</a>')

# TNLean's graph pages report when they are ready; the unpatched ones do not say.
SETTLED = """reportsGraph => {
  const graph = document.getElementById('graph')?.dataset;
  if (reportsGraph && !graph.graphvizReady && !graph.graphvizError) return false;
  const typesets = [...document.scripts].some(script => /mathjax|tex-(chtml|mml|svg)/i.test(script.src));
  return (!typesets || window.MathJax?.startup?.promise)
    && [...document.images].every(image => image.complete);
}"""

PROBLEMS = r"""async () => {
  await window.MathJax?.startup?.promise;
  const problems = [];
  const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  let text = '';
  while (walker.nextNode()) {
    if (!walker.currentNode.parentElement.closest('script, style, mjx-container'))
      text += walker.currentNode.nodeValue + ' ';
  }
  const source = /\\[(\[]|\\(begin|lean|leanok|mathlibok|notready|uses|alsoIn|proves|discussion|tenkzkernel|path)\b|\?\?/g;
  for (const found of text.matchAll(source))
    problems.push('source in the text: ' + text.slice(Math.max(0, found.index - 60), found.index + 60));
  for (const error of document.querySelectorAll('mjx-merror'))
    problems.push('MathJax: ' + (error.getAttribute('title') || error.textContent));
  for (const image of document.images)
    if (!image.naturalWidth) problems.push('missing picture: ' + image.getAttribute('src'));
  const failure = document.getElementById('graph')?.dataset.graphvizError;
  if (failure) problems.push('graph: ' + failure);
  return problems;
}"""

# One wide display may scroll inside its own box; the page as a whole may not.
SIDEWAYS = """() => {
  const root = document.documentElement;
  const escapes = element => {
    const box = element.getBoundingClientRect();
    if (!box.width || (box.right <= root.clientWidth + 1 && box.left >= -1)) return false;
    for (let outer = element.parentElement; outer && outer !== root; outer = outer.parentElement)
      if (/auto|scroll/.test(getComputedStyle(outer).overflowX)) return false;
    return true;
  };
  const found = [...document.querySelectorAll('body *')].filter(escapes)
    .map(element => `${element.tagName}.${element.getAttribute('class') || ''}`);
  if (root.scrollWidth > root.clientWidth + 1) found.push(`page width ${root.scrollWidth}`);
  return found;
}"""


async def check(browser: Browser, url: str, path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    problems = [f"renderer internals: {found[0][:200]}" for found in RENDERER_LEAK.finditer(source)]
    page = await browser.new_page(viewport={"width": WIDTHS[0], "height": 900})
    try:
        await page.goto(f"{url}/{path.name}", wait_until="domcontentloaded", timeout=TIMEOUT)
        # A folded proof has no width, so its displays would escape measurement.
        await page.add_style_tag(content=".proof_content { display: block !important; }")
        await page.wait_for_function(
            SETTLED, arg="graphvizReady" in source, timeout=TIMEOUT)
        problems += await page.evaluate(PROBLEMS)
        for width in WIDTHS:
            await page.set_viewport_size({"width": width, "height": 900})
            problems += [f"at width {width}: {found} reaches past the page"
                         for found in await page.evaluate(SIDEWAYS)]
    except Exception as error:  # a page that does not load is a finding, not the end
        problems.append(str(error))
    finally:
        await page.close()
    print(f"{path.name}: {len(problems)} problems", flush=True)
    return [f"{path.name}: {problem}" for problem in problems[:8]]


async def check_all(url: str, pages: list[Path]) -> list[str]:
    limit = asyncio.Semaphore(4)

    async def limited(browser: Browser, path: Path) -> list[str]:
        async with limit:
            return await check(browser, url, path)

    async with async_playwright() as playwright:
        browser = await playwright.chromium.launch()
        graphs = [path for path in pages if path.name.startswith("dep_graph_")]
        chapters = [path for path in pages if path not in graphs]
        found = await asyncio.gather(*(limited(browser, path) for path in chapters))
        # Each graph is laid out in the browser and needs the machine to itself.
        found += [await check(browser, url, path) for path in graphs]
        await browser.close()
    return [problem for problems in found for problem in problems]


class Handler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args: object) -> None:
        pass


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "blueprint/web").resolve()
    pages = sorted(root.glob("*.html"))
    if not pages:
        sys.exit(f"no pages under {root}")
    handler = functools.partial(Handler, directory=str(root))
    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        problems = asyncio.run(check_all(f"http://127.0.0.1:{server.server_port}", pages))
        server.shutdown()
    for problem in problems:
        print(f"::error::{problem}")
    print(f"{len(pages)} pages, {len(problems)} problems")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
