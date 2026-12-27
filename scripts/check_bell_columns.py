"""Exact small instances of docs/new-results/bell-columns.md."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


def psd_nullity(matrix):
    """Reject negative pivots, and reject a nonzero row at a zero pivot."""
    a = [list(map(Fraction, row)) for row in matrix]
    nullity = 0
    for k, row in enumerate(a):
        assert row[k] >= 0
        if not row[k]:
            assert not any(row[k:])
            nullity += 1
            continue
        for lower in a[k + 1:]:
            if lower[k]:
                ratio = lower[k] / row[k]
                for j in range(k, len(a)):
                    lower[j] -= ratio * row[j]
    return nullity


def check_word(states, occupied):
    """Build the unpinned matrix, then check the pinned comparison."""
    index = {x: j for j, x in enumerate(states)}
    h = [[0] * len(states) for _ in states]
    for x, j in index.items():
        for k in range(len(x) - 1):
            if not x[k] and x[k + 1]:
                y = x[:k] + (x[k + 1], 0) + x[k + 2:]
                t = index[y]
                h[j][j] += 4
                h[t][t] += 1
                h[j][t] -= 2
                h[t][j] -= 2
    assert psd_nullity(h) == 1
    # Each unnormalised coefficient is 2 to the sum of distances from the top.
    v = [2 ** sum(i for i, c in enumerate(reversed(x)) if c) for x in states]
    assert all(sum(a * b for a, b in zip(row, v)) == 0 for row in h)
    for x, j in index.items():
        h[j][j] += 2 * bool(x[0]) - occupied
    psd_nullity(h)


def check_height(height):
    words = defaultdict(list)
    for x in product(range(3), repeat=height):
        words[tuple(c for c in x if c)].append(x)
    assert len(words) == 2 ** (height + 1) - 1
    for word, states in words.items():
        check_word(states, bool(word))

    # The regional one-excitation sector has a single pin and path Laplacian.
    side = [[0] * height for _ in range(height)]
    side[0][0] = 1
    for k in range(height - 1):
        side[k][k] += 1
        side[k + 1][k + 1] += 1
        side[k][k + 1] -= 1
        side[k + 1][k] -= 1
    assert psd_nullity(side) == 0
    assert sum(map(sum, side)) == 1  # Rayleigh quotient on ones is 1 / height.
    return len(words)


if __name__ == "__main__":
    print("record counts for heights 1 through 6:",
          [check_height(height) for height in range(1, 7)])
