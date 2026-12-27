"""Exact finite checks for docs/new-results/word-record-area-law.md.

All weights in the strip test are recorded by integer exponents of q.
Uses only the Python standard library.
"""

from collections import defaultdict
from itertools import combinations, product


# Two columns of height three. A layer contains two single sites (0 = hole,
# 1..4 = colours), one ordinary domino, or the unique marked domino.
HOLES, PAIR, MARK = (0, 0), (5, 5), (6, 6)
LAYERS = list(product(range(5), repeat=2)) + [PAIR]
STRIP = [v[:i] + (MARK,) + v[i:] for v in product(LAYERS, repeat=2) for i in range(3)]


def inverse(t):
    return ((t - 1) ^ 1) + 1 if t in range(1, 5) else -1


def word(c, j):
    # The surviving marker determines the tags of all other letters.
    result = []
    for layer in c:
        x = layer[j]
        if x and result and result[-1] == inverse(x):
            result.pop()
        elif x:
            result.append(x)
    return tuple(result)


def parity(c):
    return sum(1 << j for j in range(2)
               if sum(0 < x[j] < 5 for x in c[:c.index(MARK)]) % 2)


def exponent(c):
    k = c.index(MARK)
    return k + 1 + sum((i + 1 if i < k else 3 - i) *
                       (1 if x == PAIR else sum(0 < t < 5 for t in x))
                       for i, x in enumerate(c))


def edges(c):
    """Undirected edges are entered in both directions by components()."""
    for i in range(2):
        a, b = c[i:i+2]
        if (a in (PAIR, MARK) and b == HOLES) or (a == HOLES and b in (PAIR, MARK)):
            yield c[:i] + (b, a) + c[i+2:], "slide", 0
        if PAIR in (a, b) or MARK in (a, b):
            continue
        for j in range(2):
            x, y = a[j], b[j]
            if (x == 0) != (y == 0) or x == inverse(y):
                t = [list(layer) for layer in c]
                t[i][j], t[i+1][j] = (y, x) if x*y == 0 else (0, 0)
                yield tuple(map(tuple, t)), "slide" if x*y == 0 else "cancel", 0
    for i in (0, 2):
        if c[i] == MARK:
            continue
        if c[i] == PAIR:
            yield c[:i] + (HOLES,) + c[i+1:], "remove", 0
        else:
            for j in range(2):
                if c[i][j]:
                    t = [list(layer) for layer in c]
                    t[i][j] = 0
                    yield tuple(map(tuple, t)), "remove", (1 << j if i == 0 else 0)


def components(boundary):
    graph = defaultdict(set)
    bits = range(4 if boundary else 1)
    for c in STRIP:
        for d, move, flip in edges(c):
            if move == ("cancel" if boundary else "remove"):
                continue
            if boundary:
                assert parity(c) ^ parity(d) == flip
                assert abs(exponent(c) - exponent(d)) == 1
            for b in bits:
                graph[c, b].add((d, b ^ flip))
                graph[d, b ^ flip].add((c, b))
    seen = set()
    for c in STRIP:
        for b in bits:
            if (c, b) in seen:
                continue
            part, stack = set(), [(c, b)]
            while stack:
                x = stack.pop()
                if x not in part:
                    part.add(x)
                    stack.extend(graph[x] - part)
            seen.update(part)
            yield part
    assert len(seen) == len(bits) * len(STRIP)


def check_strip():
    records = set()
    for part in components(False):
        words = {tuple(word(c, j) for j in range(2)) for c, _ in part}
        assert len(words) == 1 and not records.intersection(words)
        records.update(words)
    parts = list(components(True))
    survive = [part for part in parts if all(c[0] != MARK or b == 0 for c, b in part)]
    assert survive == [{(c, parity(c)) for c in STRIP}]
    assert (len(STRIP), len(records), len(parts)) == (2028, 1302, 4)
    print(len(STRIP), "placements,", len(records), "regional components,",
          len(parts), "contact components,", len(survive), "survives")


def check_sources():
    """Check incompatibility of overlapping source patterns in the 4³ cube."""
    terms = []
    for z, x in product(range(4), range(16)):
        if z == 0:
            terms.append({(x, z): "marked"})  # even ignoring direction and bit
        for tag, step in (("lower", -1), ("upper", 1)):
            for colour in range(4):
                e = {(x, z): (tag, colour)}
                if 0 <= z + step < 4:
                    e[x, z + step] = tag  # hole
                terms.append(e)
        for y in (x + 1, x + 4):
            if y >= 16 or (y == x + 1 and y % 4 == 0):
                continue
            for tag, step in (("lower", -1), ("upper", 1), ("marked", -1)):
                if tag == "marked" and z == 0:
                    continue
                e = {(x, z): (tag, "arrow", y - x), (y, z): (tag, "arrow", x - y)}
                if 0 <= z + step < 4:
                    e[x, z + step] = e[y, z + step] = "lower" if tag == "marked" else tag
                terms.append(e)
    def compatible(u, v):
        # The bottom marked penalty allows any marked arrow direction.
        if u == "marked" or v == "marked":
            other = v if u == "marked" else u
            return other == "marked" or (isinstance(other, tuple) and other[0] == "marked")
        return u == v

    pairs = 0
    for a, b in combinations(terms, 2):
        shared = a.keys() & b.keys()
        if shared:
            assert any(not compatible(a[k], b[k]) for k in shared)
            pairs += 1
    assert pairs == 20156
    print(pairs, "overlapping source pairs, all incompatible")


if __name__ == "__main__":
    check_strip()
    check_sources()
