"""Small exact checks for commuting-torus-grounds.md. Run with Python 3."""

from fractions import Fraction
from itertools import product


def equal_pair_overlap(height, k):
    """Each column of bits labels the Bell bonds across one of two interfaces."""
    assignments = list(product(range(2), repeat=2 * height))
    return Fraction(
        sum(a == a[1:] + a[:1] for a in product(assignments, repeat=k)),
        len(assignments) ** k,
    )


def score(lengths):
    switches = sum(left != right for left, right in zip(lengths, lengths[1:] + lengths[:1]))
    return sum(lengths) + switches


def canonical_rotation(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def minimum_grids(b, side):
    """A bit is 1 for length b+1 and 0 for length b."""
    grids = []
    for count in range((side + b) // (b + 1), side // b + 1):
        grids.extend(
            word
            for word in product(range(2), repeat=count)
            if count * b + sum(word) == side
        )
    minimum = min(map(score, grids))
    return {canonical_rotation(g) for g in grids if score(g) == minimum}


def main():
    terms = {(e, f, next_e): -3 * e - f + 2 * next_e
             for e, f, next_e in product(range(2), repeat=3)}
    assert min(terms.values()) == -4
    assert {bits for bits, value in terms.items() if value == -2} == {(1, 1, 1)}
    for height in (1, 2):
        for k in range(1, 5):
            assert equal_pair_overlap(height, k) == Fraction(4) ** (height * (1 - k))

    count = 0
    for b in range(3, 10):
        for side in range(b * b, b * b + 4 * b):
            n, j = divmod(side, b)
            assert minimum_grids(b, side) == {(0,) * (n - j) + (1,) * j}
            count += 1
    print(f"Checked the local spectrum, 8 replica overlaps, and {count} grid minima.")


if __name__ == "__main__":
    main()
