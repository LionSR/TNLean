#!/usr/bin/env python3
"""Small independent checks for the proof of exact physical blocking.

Run with Python 3 and NumPy. Coordinates here are coarse cells. The loops only
check finite cases. No thermodynamic or spectral inference is made from them.
"""
from functools import lru_cache
from itertools import combinations, product
import numpy as np


def geometry(nx, bands):
    """Check all pair placements, including the periodic seam, in Section 3."""
    assert nx % 2 == 0 and nx >= 8 and bands >= 4
    ny = 3 * bands
    pairs = [frozenset([x, (x+1) % nx]) for x in range(nx)]
    windows = [frozenset((x+t) % nx for t in range(3)) for x in range(0, nx, 2)]
    rows = [frozenset(range(3*i, 3*i+3)) for i in range(bands)]
    rules = []
    for i, window in product(range(bands), windows):
        j = (i+1) % bands
        wide = set(product(window, rows[i] | rows[j]))
        facing = set(product(window, (3*i+2, (3*i+3) % ny)))
        checks = [set(product(pair, rows[k])) for pair in pairs if pair & window
                  for k in (i, j)]
        assert len(checks) == 8
        rules.append((i, wide, facing, checks))
    for i, X, x, E in rules:
        assert all(not (X & p) or p in E for k, Y, y, F in rules for p in F)
        assert all(any(z in u for u in E) for z in X)
    for (i, X, x, E), (j, Y, y, F) in combinations(rules, 2):
        if i == j:
            for p in E + F:
                assert p <= X or p <= Y or not (p & X) or not (p & Y)
        else:
            assert not (x & y)
            for p in E + F:
                if p & x and p & y:
                    # The shared band splits into overlapping two-row pieces.
                    start = 3 * (min(t for _, t in p) // 3)
                    halves = [{z for z in p if z[1] != start + k} for k in (0, 2)]
                    assert p == halves[0] | halves[1]
                    assert all(not (h & x) or not (h & y) for h in halves)
    for x, y in product(range(nx), range(ny)):
        tile = set(product([x, (x+1) % nx], [y, (y+1) % ny]))
        assert any(tile <= X for _, X, _, _ in rules)
    return rules


@lru_cache(None)
def support(mask):
    """The four-qubit W marginal support, with identity on omitted sites."""
    inside = list(mask)
    outside = [i for i in range(4) if i not in inside]
    basis = np.eye(16)
    p = np.zeros((16, 16))
    for bits in product((0, 1), repeat=len(outside)):
        z = sum(v << k for k, v in zip(outside, bits))
        if outside:
            p += np.outer(basis[z], basis[z])
        if inside:
            v = sum(basis[z + (1 << k)] for k in inside)
            p += np.outer(v, v) / len(inside)
    return p


def comm(a, b):
    return np.linalg.norm(a @ b - b @ a)


def example():
    """Work factor by factor, avoiding the many-body matrix on the full torus."""
    nx, bands = 10, 5
    rules = geometry(nx, bands)
    ny = 3 * bands
    raw, dressed = 0., 0.
    for u, v in product(range(nx), range(ny)):
        square = [((u+i) % nx, (v+j) % ny) for i, j in product(range(2), repeat=2)]

        def p(z):
            return support(tuple(i for i, pt in enumerate(square) if pt in z))

        before, after = [], []
        joint = np.eye(16)
        for _, X, _, E in rules:
            if not any(pt in check for pt in square for check in E):
                continue
            e = np.eye(16)
            for check in E:
                assert comm(e, p(check)) < 1e-10
                e = e @ p(check)
            T = e @ p(X) @ e
            vals, vecs = np.linalg.eigh(T)
            assert vals.min() > -1e-10 and vals.max() < 1 + 1e-10
            good = vecs[:, vals > 1-1e-9]
            F = good @ good.T
            for q in (e, p(X)):
                assert np.linalg.norm(q @ F - F) < 1e-10
            before.append(p(X))
            after.append(F)
            joint = joint @ F
        raw = max(raw, max(comm(a, b) for a, b in combinations(before, 2)))
        dressed = max(dressed, max(comm(a, b) for a, b in combinations(after, 2)))
        assert np.linalg.norm(joint - support((0, 1, 2, 3))) < 1e-9
    assert raw > .1 and dressed < 1e-10
    print(f"W plaquettes: largest local commutator {raw:.6g} before, {dressed:.2g} after")
    print("Each joint support is exactly the W line to numerical tolerance.")


def xor_test():
    """Exact integer weights, p=1/3. Independence would force a zero determinant."""
    for n in range(3, 12):
        counts = {}
        for bits in product(range(2), repeat=n+1):
            y = tuple(a ^ b for a, b in zip(bits, bits[1:]))
            table = counts.setdefault(y[1:-1], [0]*4)
            table[2*y[0]+y[-1]] += 2**bits.count(0)
        assert len(counts) == 2**(n-2)
        assert all(a*d != b*c for a, b, c, d in counts.values())
    print("XOR example: every conditioned table has nonzero determinant for n=3,...,11.")


if __name__ == "__main__":
    sizes = list(product(range(8, 25, 2), range(4, 9)))
    for size in sizes:
        geometry(*size)
    print(f"Geometry: all {len(sizes)} periodic grids passed.")
    example()
    xor_test()
