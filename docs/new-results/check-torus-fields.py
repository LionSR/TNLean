"""Exact small checks for torus-typical-marginals.md. Only Python 3 is needed."""

from fractions import Fraction
from itertools import combinations, product


def row_slopes(side, t):
    """Enumerate all minimizers of a horizontal Ising ring."""
    data = []
    for row in product((-1, 1), repeat=side):
        pairs = list(zip(row, row[1:] + row[:1]))
        a = pairs.count((1, 1))
        b = pairs.count((-1, -1))
        energy = sum(x * y for x, y in pairs) - t * sum(row)
        assert sum(row) == a - b
        assert (a + b) % 2 == side % 2
        assert energy == -side + (2 - t) * a + (2 + t) * b
        data.append((energy, -Fraction(sum(row), side)))
    minimum = min(x[0] for x in data)
    return {slope for energy, slope in data if energy == minimum}


def clock_words(base, side):
    """Check the two allowed transitions locally, including the periodic seam."""
    def extend(prefix):
        a = prefix[-1]
        choices = (base, 0) if a == base - 1 else ((a + 1) % (base + 1),)
        if len(prefix) == side:
            if prefix[0] in choices:
                yield tuple(prefix)
            return
        for b in choices:
            yield from extend(prefix + [b])

    for a in range(base + 1):
        yield from extend([a])


def recorded_bits(xword, yword):
    """Leave every unneeded site free, including the data and the index strip."""
    zeros, ones = set(), set()
    for x, a in enumerate(xword):
        for y, b in enumerate(yword):
            if a == 0:
                zeros.add((x, y))
            elif b == 0:
                ones.add((x, y))
            elif a == 1:
                zeros.add((x, y))
    return zeros, ones


def check_grids(base, side, span):
    words = list(clock_words(base, side))
    assert len({tuple(i for i, x in enumerate(w) if x == 0) for w in words}) == len(words)
    assert min(w.count(base) for w in words) == side % base
    for w in words:
        assert w.count(0) == w.count(1) > span
        assert side == base * w.count(0) + w.count(base)
    # Test all relative translations. The clock family is itself translation invariant.
    test = set(product(range(span), repeat=2))
    grids = [recorded_bits(x, y) for x, y in product(words, repeat=2)]
    comparisons = 0
    for (a, b), (c, d) in combinations(grids, 2):
        assert ((a & d) | (c & b)) - test
        comparisons += 1
    return comparisons


def main():
    for side in range(3, 12):
        for field in (Fraction(1, 3), 1, Fraction(7, 4)):
            assert row_slopes(side, field) == {-Fraction(side % 2, side)}
        at_two = row_slopes(side, 2)
        assert min(at_two) == -1 and max(at_two) == -Fraction(side % 2, side)
    print("Ising row slopes and degeneracies checked for sides 3 through 11")
    total = sum(check_grids(*case) for case in [(5, 17, 2), (5, 23, 2), (6, 25, 2)])
    # On side 30 both five lengthened gaps of size six and six ordinary gaps of
    # size five are possible for the base-five clock.
    extra = [w.count(5) for w in clock_words(5, 30)]
    assert set(extra) == {0, 5}
    assert sum(Fraction(1, 4 ** (30 * k)) for k in extra if k) < Fraction(6, 2**30)
    print(f"Exterior records checked for {total} pairs of grids, plus a mixed gap count")


if __name__ == "__main__":
    main()
