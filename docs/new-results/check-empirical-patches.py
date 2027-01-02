"""Exact checks of the interpolation and single-column steps.

Run python3 -S docs/new-results/check-empirical-patches.py.
All comparisons use rational numbers. The two test filters do not commute.
"""

from fractions import Fraction as F
from itertools import product


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(u, v)] for u, v in zip(a, b)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(u, v)) for v in zip(*b)] for u in a]


def outer(x, y):
    return [[a*b for b in y] for a in x]


def kron(a, b):
    return [[x*y for x in u for y in v] for u in a for v in b]


def power(a, n):
    result = eye(len(a))
    while n:
        if n % 2:
            result = mul(result, a)
        a = mul(a, a)
        n //= 2
    return result


def squared(a):
    return sum(x*x for row in a for x in row)


def count_filter(p, n):
    """Compare the two-site filter to its three product terms."""
    assert mul(p, p) == p
    k = add(kron(p, eye(2)), kron(eye(2), p))
    y = scale(F(1, 4), add(k, scale(-1, eye(4))))
    direct = power(add(eye(4), scale(-1, mul(y, y))), n)

    def g(z):
        factor = add(eye(2), scale(z - 1, p))
        return kron(factor, factor)

    one = scale(F(1, 2), add(g(1), scale(-1, g(-1))))
    assert mul(one, one) == one
    assert mul(k, one) == one
    assert sum(one[j][j] for j in range(4)) == 2
    alpha = F(15, 16)**n
    assert direct == add(scale(alpha, eye(4)), scale(1-alpha, one))
    # Also use the three nonnegative nodes 0, 1, 2 from the Lean proof.
    c = [3 * (alpha - 1) / 2, 2 - alpha, (alpha - 1) / 2]
    assert all(sum(c[z] * z**j for z in range(3)) == target
               for j, target in enumerate([alpha, 1, alpha]))
    assert direct == add(scale(c[0], g(0)), add(scale(c[1], g(1)), scale(c[2], g(2))))
    return direct


def singlet():
    omega = [0, 1, -1, 0]
    rho = scale(F(1, 2), outer(omega, omega))
    sigma = add(rho, scale(F(1, 16), outer([1, 0, 0, 0], omega)))
    # The rank-one perturbation has one singular value.
    assert squared(add(sigma, scale(-1, rho))) == F(2, 16**2) < F(1, 8)**2
    assert sigma[0][1] != sigma[1][0]
    p = outer([0, 1], [0, 1])
    v = [F(3, 5), F(4, 5)]
    q = outer(v, v)
    n = 64
    f, g = count_filter(p, n), count_filter(q, n)
    assert mul(f, g) != mul(g, f)
    assert mul(f, rho) == mul(g, rho) == rho
    filtered = mul(g, mul(f, sigma))
    assert squared(add(filtered, scale(-1, rho))) < F(1, 500)**2
    selected = [row[1] for row in filtered]
    total = sum(x*x for x in selected)
    assert total > 0
    # Average both one-site marginals of the normalized pure column.
    a = [selected[:2], selected[2:]]
    b = list(zip(*a))
    avg = scale(1 / (2*total), add(mul(a, b), mul(b, a)))
    delta = add(avg, scale(F(-1, 2), eye(2)))
    assert delta[0][0] + delta[1][1] == 0 and delta[1][0] == delta[0][1]
    # For a traceless real symmetric 2 by 2 matrix this is the squared full trace norm.
    trace_error_sq = 4 * (delta[0][0]**2 + delta[0][1]**2)
    assert 0 < trace_error_sq < F(1, 250)**2
    return trace_error_sq


def color_count(m, r):
    seen = set()
    for a, b in product(range(m-r+1), repeat=2):
        for i, j in product(range(r), repeat=2):
            site_with_color = (a % r, b % r, a+i, b+j)
            assert site_with_color not in seen
            seen.add(site_with_color)
    assert len(seen) == r*r*(m-r+1)**2
    return (m-r+1)**2


if __name__ == "__main__":
    assert F(1, 8)**2 / (F(1, 8)**2 + F(7, 8)**2 / 64) == F(64, 113)
    squared_error = singlet()
    placements = sum(color_count(m, r) for m in range(1, 17) for r in range(1, m+1))
    print("Verified noncommuting filters and the trace-norm bound 1/250.")
    print("Verified", placements, "window placements.")
