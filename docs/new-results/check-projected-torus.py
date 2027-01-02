"""Exact checks for projected-torus.md. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


def marginal(ket, site):
    """Trace out all but one qubit, normalizing a sparse real ket."""
    basis = defaultdict(lambda: [0, 0])
    for word, a in ket.items():
        basis[word & ~(1 << site)][(word >> site) & 1] += a
    z = sum(a*a for a in ket.values())
    return tuple(F(sum(row[i]*row[j] for row in basis.values()), z)
                 for i, j in product(range(2), repeat=2))


def mean(ket, sites):
    return tuple(sum(col)/len(sites) for col in zip(*(marginal(ket, s) for s in sites)))


def example():
    """The 54 unused plus states contribute a scalar after marginalization."""
    data = [x + 4*y for x, y in product(range(3), repeat=2)]
    center = 1 << 5
    tag = 1 << 12
    plus = {0: 1, center: 1}
    minus = {0: 1, center: -1}
    recorded = {0: 2, center: 2, tag: 1, tag | center: -1}
    unrecorded = {0: 3, center: 1}
    average = tuple((4*a + b)/5 for a, b in zip(mean(plus, data), mean(minus, data)))
    assert average == (F(17, 18), F(1, 30), F(1, 30), F(1, 18))
    assert mean(recorded, data) == average
    assert all(mean(ket, data) != average for ket in (plus, minus, unrecorded))
    assert marginal(unrecorded, 5)[0] == F(9, 10)
    assert marginal(recorded, 5)[0] == F(1, 2)
    return average


def fold(m):
    """Exhaust all translated k-by-k supports, including the two seams."""
    n = 2*m
    coords = list(product(range(n), repeat=2))
    axis = [min(i, n-1-i) for i in range(n)]
    owner = {(i, j): (axis[i], axis[j]) for i, j in coords}
    assert set(Counter(owner.values()).values()) == {4}
    assert all(abs(axis[i] - axis[i-1]) <= 1 for i in range(n))
    for k in range(1, n+1):
        footprints = Counter()
        for x, y in coords:
            s = frozenset(owner[(x+i) % n, (y+j) % n]
                          for i, j in product(range(k), repeat=2))
            footprints[s] += 1
            a, b = owner[x, y]
            assert max(abs(i-a)+abs(j-b) for i, j in s) <= 2*k
        assert max(footprints.values()) <= 4*k*k
    return n**3


if __name__ == "__main__":
    print("Mean on nine qubits (row-major order):", *example())
    print("Translated supports checked:", sum(fold(m) for m in range(1, 9)))
