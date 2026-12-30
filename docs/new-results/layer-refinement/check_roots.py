#!/usr/bin/env python3
"""Exact finite checks for layer refinement. Run with Python 3.10+.

Only the standard library is used. The candidate search loops over *all*
permutations, subsets and character exponents, without imposing the cycle or
phase restrictions. Exhaustiveness among arbitrary CP maps is proved in Lean.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
from math import factorial, prod


@dataclass(frozen=True)
class Term:
    """Weight times a unitary channel, one fourth root of unity per row.

    The unitary has U[x, col[x]] = i**exp[x]. Normalize by the sum of weights.
    """

    weight: int
    col: tuple
    exp: tuple

    def times(self, other):
        return Term(
            self.weight * other.weight,
            tuple(other.col[j] for j in self.col),
            tuple((e + other.exp[j]) % 4 for e, j in zip(self.exp, self.col)),
        )


def channels(rates, perm, active, exponents):
    """Construct monomial Kraus operators directly from the two local letters."""
    k = len(rates)
    configs = list(product(range(4), repeat=k))
    code = {x: n for n, x in enumerate(configs)}
    result = []
    for bits in product(*(range(2) if j in active else range(1) for j in range(k))):
        weight = prod(rates[j][bits[j]] for j in active)
        col = tuple(code[tuple((x[j] + bits[j]) % 4 for j in perm)] for x in configs)
        exp = tuple(
            (sum(c * a for c, a in zip(exponents, x))
             + 2 * sum(x[j] == 0 and bits[j] == 0 for j in active)) % 4
            for x in configs
        )
        result.append(Term(weight, col, exp))
    return result


def compose(left, right):
    return [a.times(b) for a in left for b in right]


def diagonal(terms, x):
    counts = Counter()
    for term in terms:
        counts[term.col[x]] += term.weight
    return counts


def total(terms):
    return sum(a.weight for a in terms)


def same_diagonal(left, right):
    for x in range(len(left[0].col)):
        a, b = diagonal(left, x), diagonal(right, x)
        if a.keys() != b.keys() or any(a[i] * total(right) != b[i] * total(left) for i in a):
            return False
    return True


def choi_dot(left, right):
    """Unnormalized Choi inner product via |Tr(U* V)|² in Gaussian integers."""
    answer = 0
    for a in left:
        for b in right:
            counts = [0] * 4
            for x, y, i, j in zip(a.col, b.col, a.exp, b.exp):
                if x == y:
                    counts[(i - j) % 4] += 1
            answer += a.weight * b.weight * (
                (counts[0] - counts[2]) ** 2 + (counts[1] - counts[3]) ** 2
            )
    return answer


def same_channel(left, right):
    """Test vanishing squared Frobenius distance after clearing denominators."""
    u, v = total(left), total(right)
    return (v * v * choi_dot(left, left) + u * u * choi_dot(right, right)
            == 2 * u * v * choi_dot(left, right))


def powers(terms, p):
    current = terms
    for n in range(p):
        yield current
        if n + 1 < p:
            current = compose(current, terms)


def check_roots(rates, p):
    k = len(rates)
    all_sites = range(k)
    target = channels(rates, all_sites, all_sites, (0,) * k)
    roots = []
    for perm in permutations(all_sites):
        for flags in product((False, True), repeat=k):
            active = [j for j in all_sites if flags[j]]
            trial = channels(rates, perm, active, (0,) * k)
            # Phases disappear on the diagonal, so this filter is exact.
            if not same_diagonal(list(powers(trial, p))[-1], target):
                continue
            for exp in product(range(4), repeat=k):
                candidate = channels(rates, perm, active, exp)
                chain = list(powers(candidate, p))
                if not same_channel(chain[-1], target):
                    continue
                for n, terms in enumerate(chain, start=1):
                    # Distinct columns in row zero certify linear independence.
                    assert len({a.col[0] for a in terms}) == len(terms) == 2 ** (k * n // p)
                assert all(not same_channel(old, candidate) for old in roots)
                roots.append(candidate)
    mult = Counter(rates).values()
    expected = 0 if any(n % p for n in mult) else (
        4 ** (k - k // p) * prod(factorial(n) // factorial(n // p) for n in mult)
    )
    assert len(roots) == expected
    print(f"weights {rates}, p={p}: {len(roots)} distinct maps")


def multiply(a, b):
    return [[sum(i * j for i, j in zip(r, c)) for c in zip(*b)] for r in a]


def check_block(rows, p):
    """Use dense, noncanonical integer letters, independent of the clock model."""
    sites = range(rows * p)
    configs = list(product(range(2), repeat=len(sites)))

    def entry(a, j, x, y):
        return (2 + 3 * j + a) * (x - y) + (2 * a - 1) * (1 + x * y) + j

    def fine(a):
        # Row j has slots jp, ..., jp+p-1. The first letter acts, then rotate.
        return [
            [prod(entry(a[j], j, x[j * p], y[j * p + p - 1]) for j in range(rows))
             * all(x[i] == y[i - 1] for i in sites if i % p)
             for y in configs]
            for x in configs
        ]

    letters = {a: fine(a) for a in product(range(2), repeat=rows)}
    for word in product(letters, repeat=p):
        actual = letters[word[0]]
        for a in word[1:]:
            actual = multiply(actual, letters[a])
        target = [
            [prod(entry(word[i % p][i // p], i // p, x[i], y[i]) for i in sites)
             for y in configs]
            for x in configs
        ]
        assert actual == target
    # Independent fine-ring contraction. Each row carries a single bond
    # variable per site and the other end of the bond is p sites ahead.
    for n in range(1, 6):
        for word in product(letters, repeat=n):
            actual = letters[word[0]]
            for a in word[1:]:
                actual = multiply(actual, letters[a])
            expected = prod(
                sum(prod(entry(word[i][j], j, v[i], v[(i + p) % n]) for i in range(n))
                    for v in product(range(2), repeat=n))
                for j in range(rows)
            )
            assert sum(actual[i][i] for i in range(len(actual))) == expected
    print(f"integer letters, {rows} rows, p={p}: blocked matrices and fine rings agree")


if __name__ == "__main__":
    check_block(2, 2)
    check_block(1, 3)
    third, half, other = (2, 1), (1, 1), (1, 2)
    for rates, order in [
        ((third,), 2),
        ((third, third), 2),
        ((half, half), 2),
        ((third, other), 2),
        ((half, half, half), 2),
        ((third, third, third), 3),
    ]:
        check_roots(rates, order)
