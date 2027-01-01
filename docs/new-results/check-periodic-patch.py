"""Exact Bell-pair checks for periodic-patch.md. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb


PERIOD = 6


def clocks(side):
    """Enumerate closed words using only the one-step relation."""
    def extend(w):
        p = w[-1]
        successors = ([p + 1] if p < PERIOD else []) + ([0] if p >= PERIOD - 1 else [])
        if len(w) == side:
            if w[0] in successors:
                yield w
        else:
            for i in successors:
                yield from extend(w + (i,))

    for i in range(PERIOD + 1):
        yield from extend((i,))


def predicted(p):
    """Marginal in order 00, 01, 10, 11 for regular-phase mass p."""
    z = p**2
    return ((1 - p - 3*z, 0, 0, z), (0, 2*z, 0, 0),
            (0, 0, 2*z, 0), (z, 0, 0, p - z))


def direct(side):
    """Build the full coherent ket, then trace outside the first horizontal pair.

    These small sizes have the same number of extra positions in every
    word. A common amplitude divides out on normalizing the final state.
    """
    words = list(clocks(side))
    assert len({w.count(PERIOD) for w in words}) == 1
    ket = Counter()
    for xs, ys in product(words, repeat=2):
        marker = 0
        bells = []
        for y, j in enumerate(ys):
            for x, i in enumerate(xs):
                bit = 1 << (x + side*y)
                if j == 2 and i != 2:
                    marker |= bit
                if j in (4, 5) and i == 4:
                    assert xs[(x + 1) % side] == 5
                    bells.append(bit | (1 << ((x + 1) % side + side*y)))
        configurations = [marker]
        for pair in bells:
            configurations += [s | pair for s in configurations]
        ket.update(configurations)

    outside = defaultdict(lambda: [0]*4)
    for bits, amplitude in ket.items():
        observed = 2*(bits & 1) + ((bits >> 1) & 1)
        outside[bits >> 2][observed] += amplitude
    norm_sq = sum(x*x for x in ket.values())
    rho = tuple(tuple(Fraction(sum(x[i]*x[j] for x in outside.values()), norm_sq)
                      for j in range(4)) for i in range(4))
    p = Fraction(sum(w[0] == 0 for w in words), len(words))
    assert rho == predicted(p), (side, rho, p)
    return len(ket)


def check(side):
    """Cross-check closed words, exact weights, marker locations and the error bound."""
    words = list(clocks(side))
    d = PERIOD
    counts = Counter(w.count(d) for w in words)
    expected = {side - d*k: Fraction(side*comb(k, side-d*k), k)
                for k in range(1, side//d + 1) if 0 <= side-d*k <= k}
    assert counts == expected
    weights = [Fraction(1, (d+1)**(2*side*w.count(d))) for w in words]
    total = sum(weights)
    mass = [sum(a for w, a in zip(words, weights) if w[0] == i)/total for i in range(d+1)]
    assert all(m == mass[0] for m in mass[:-1])
    assert sum(mass) == 1
    assert mass[-1] <= Fraction(d, side) + Fraction(1, (d+1)**side)
    if side == 37:
        assert mass[0] == Fraction(6, 37)
    if side == 42:
        extra = Fraction(1, 7**504)
        assert mass[0] == (1 + extra)/(6 + 7*extra)
    assert len({tuple(i for i, p in enumerate(w) if p == 2) for w in words}) == len(words)
    for w in words:
        assert w.count(2) > 2 and w.count(3) > 2
        for a in range(side):
            for t, phase in product(range(2), (2, 4, 5)):
                assert (w[(a+t) % side] == phase) == (w[a]+t == phase)

    # Each phase at this anchor is read directly from the cyclic word.
    joint = Counter()
    for w, weight in zip(words, weights):
        joint[w[:2]] += weight / total
    rho = [[0]*4 for _ in range(4)]
    for (i, j), px in joint.items():
        for y, py in enumerate(mass):
            c = px*py
            if y in (4, 5) and (i, j) == (4, 5):
                for a, b in product((0, 3), repeat=2):
                    rho[a][b] += c/2
            elif y in (4, 5) and (i in (4, 5) or j in (4, 5)):
                a = 2 if i in (4, 5) else 1
                rho[0][0] += c/2
                rho[a][a] += c/2
            else:
                a = 2*(y == 2 and i != 2) + (y == 2 and j != 2)
                rho[a][a] += c
    assert tuple(map(tuple, rho)) == predicted(mass[0])
    return len(words)


if __name__ == "__main__":
    # Direct finite checks can work below the sufficient large-size threshold.
    print("Full coherent ket support", [(n, direct(n)) for n in (12, 13, 14)])
    print("Cyclic words at sides 36 through 60", sum(check(n) for n in range(36, 61)))
    print("Limiting two-spin marginal times 36")
    for row in predicted(Fraction(1, 6)):
        print(*(36*x for x in row))
