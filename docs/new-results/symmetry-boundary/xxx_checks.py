"""Independent exact spectra on the spin rings in xxx.md.

The only degrees of freedom are the original spins. Translation, magnetic
weight, and global spin are resolved before testing the energy inequalities.
No Bethe ansatz or transfer matrix is used in the level counts.
"""

from functools import lru_cache
from sympy import Rational, expand, cos, sin, pi, sqrt, floor


def rotate(x, n):
    return ((x << 1) & ((1 << n) - 1)) | (x >> (n - 1))


def orbit(x, n):
    r = [x]
    y = rotate(x, n)
    while y != x:
        r.append(y)
        y = rotate(y, n)
    return r


@lru_cache(None)
def column_traces(n, down):
    """tr(U^j (-2H)^r). One initial column per translation orbit."""
    spins = [x for x in range(1 << n) if x.bit_count() == down]
    cycles = [orbit(x, n) for x in spins if x == min(orbit(x, n))]
    masks = [(1 << j) | (1 << ((j + 1) % n)) for j in range(n)]
    edges = {x: [x ^ a for a in masks if 0 < (x & a) < a] for x in spins}
    traces = [[0] * n for _ in range((len(spins) + n - 1) // n + n + 1)]
    for cycle in cycles:
        col = {x: int(x == cycle[0]) for x in spins}
        for row in traces:
            for j in range(n):
                row[j] += len(cycle) * col[cycle[-j % len(cycle)]]
            col = {x: len(edges[x]) * col[x] - sum(col[y] for y in edges[x])
                   for x in spins}
    return traces


@lru_cache(None)
def moments(n, down, j):
    # The traces are real, so the sine terms cancel.
    weights = [cos(2 * pi * j * a / n) / n for a in range(n)]
    return [expand(sum(x * y for x, y in zip(row, weights)))
            for row in column_traces(n, down)]


def coefficients(n, down, j, highest):
    power = moments(n, down, j)[:]
    if highest:
        # Subtract the next magnetic weight with the same momentum.
        small = moments(n, down - 1, j)
        power = [x - (small[i] if i < len(small) else 0) for i, x in enumerate(power)]
        assert power[0] < len(small)
    degree = int(power[0])
    assert power[0] == degree and 0 <= degree < len(power)
    c = [Rational(1)]
    for k in range(1, degree + 1):
        c.append(expand(-sum(c[k - i] * power[i] for i in range(1, k + 1)) / k))
    return c


def sign(x, d):
    r = expand(x)
    a, b = r.coeff(sqrt(d), 0), r.coeff(sqrt(d))
    assert a.is_Rational and b.is_Rational and r == a + b * sqrt(d)
    if a * a > d * b * b:
        return 1 if a > 0 else -1
    return 1 if b > 0 else (-1 if b < 0 else 0)


def count_above(c, bound, d):
    """Number of eigenvalues strictly above bound by real-rootedness."""
    z = [c[0]]
    for b in c[1:]:
        z = [z[0]] + [x * bound + y for x, y in zip(z, z[1:])] + [z[-1] * bound + b]
    signs = [sign(x, d) for x in z if x]
    return sum(a * b < 0 for a, b in zip(signs, signs[1:]))


def run():
    total = 0
    for n, d in [(4, 2), (6, 3), (8, 2), (10, 5)]:
        for j in range(n // 2 + 1):
            p = 2 * j * pi / n
            ground = j == (n // 2 % 2) * (n // 2)
            c = coefficients(n, n // 2, j, False)
            witness = coefficients(n, n // 2 - int(not ground), j, True)
            # Rational enclosures of log(2), pi and |sin(p)|.
            lo = floor(10**6 * sin(p)) / 10**6
            hi = lo + Rational(1, 10**6)
            assert lo <= sin(p) <= hi
            lower = 2 * n * Rational(693147, 10**6) - Rational(355, 113) * hi
            upper = 2 * n * Rational(693148, 10**6) - Rational(333, 106) * lo
            err = Rational(3, 2) * (Rational(1, n - 1) + Rational(1, n + 1))
            # This checks the explicit lower bound on H and a finite
            # upper diagnostic with error 4/n for the indicated spin.
            assert count_above(c, lower + err, d) == 0, (n, j, c)
            assert count_above(witness, upper - Rational(8, n), d) >= 1, (n, j, witness)
            total += (1 if j in (0, n // 2) else 2)
    print(f"Heisenberg: {total} momenta with all-state lower and spin-resolved upper tests.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are enabled.")
    run()
