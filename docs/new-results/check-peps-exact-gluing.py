"""Exact arithmetic checks for PEPS gluing through a closed separator.

Run with python3 -S docs/new-results/check-peps-exact-gluing.py.
Rows are rational, hence their ranks are the same over the complex numbers.
Kernel vectors are flattened in (left, right) order. Pairings are bilinear.
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def reduce_rows(vectors, n):
    """Return a row basis in reduced echelon form and its pivot columns."""
    rows = [[Fraction(x) for x in row] for row in vectors]
    assert all(len(row) == n for row in rows)
    pivots = []
    for j in range(n):
        p = len(pivots)
        k = next((i for i in range(p, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        a = rows[p][j]
        rows[p] = [x / a for x in rows[p]]
        for i in range(len(rows)):
            if i != p and rows[i][j]:
                c = rows[i][j]
                rows[i] = [x - c*y for x, y in zip(rows[i], rows[p])]
        pivots.append(j)
    return rows[:len(pivots)], pivots


def basis(vectors, n):
    return reduce_rows(vectors, n)[0]


def null(vectors, n):
    rr, pivots = reduce_rows(vectors, n)
    out = []
    for i in range(n):
        if i not in pivots:
            w = [Fraction(j == i) for j in range(n)]
            for j, row in zip(pivots, rr):
                w[j] = -row[i]
            out.append(w)
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def columns(kernel, left, right, phi=None):
    """All active left slices, or only the slices at a given functional."""
    if phi is None:
        raw = (x[j::right] for x in kernel for j in range(right))
    else:
        raw = ([dot(x[i*right:(i+1)*right], phi) for i in range(left)]
               for x in kernel)
    return basis(raw, left)


def compatible(kernel, left, right, phi=None):
    """Solve the simultaneous right-column equations by annihilators."""
    slices = columns(kernel, left, right, phi)
    annihilator = null(kernel, left*right)
    return null(([dot(a, b[j::right]) for j in range(right)]
                 for a in slices for b in annihilator), right)


def eliminate(kernel, left, right, reverse=False):
    """Take one admissible column and remove it with a coordinate cut."""
    k = basis(kernel, left*right)
    history = [len(k)]
    while k:
        choices = compatible(k, left, right)
        if not choices:
            return False, history
        v = choices[-1 if reverse else 0]
        j = next(i for i in range(right) if v[i])
        v = [x/v[j] for x in v]
        nxt = basis(([x[s] - x[(s//right)*right+j]*v[s % right]
                      for s in range(left*right)] for x in k), left*right)
        assert len(nxt) == len(k) - len(columns(k, left, right))
        k = nxt
        history.append(len(k))
        assert len(history) <= right+1
    return True, history


def probe(kernel, left, right, phi):
    """Direct three-image test, independent of the elimination algorithm.

    The quotient is one dimensional. Take physical left labels indexed by
    the basis of the kernel and a right basis spanning the hyperplane.
    """
    assert any(phi)
    k = basis(kernel, left*right)
    middle = null(k, left*right)
    y = null([phi], right)
    a = [[dot(x[i*right:(i+1)*right], phi) for i in range(left)] for x in k]
    size = len(k)*len(middle)

    def pair(f, w):
        return [sum(f[p][i]*b[i*right+j]*w[j]
                    for i in range(left) for j in range(right))
                for p in range(len(k)) for b in middle]

    u = [pair(a, e) for e in null([], right)]
    v = [pair([f[p*left:(p+1)*left] for p in range(len(k))], w)
         for w in y for f in null([], len(k)*left)]
    d = [pair(a, w) for w in y]
    extra = len(basis(u, size)) + len(basis(v, size)) - len(basis(u+v, size))
    extra -= len(basis(d, size))
    assert extra >= 0
    ok = any(dot(phi, w) for w in compatible(k, left, right, phi))
    assert (extra == 0) == ok
    return extra


def shear(e, left, right):
    """Apply invertible triangular maps to both legs."""
    x = list(e)
    for i, j in product(range(1, left), range(right)):
        x[i*right+j] += (i+1)*x[(i-1)*right+j]
    for i, j in product(range(left), range(1, right)):
        x[i*right+j] -= j*x[i*right+j-1]
    return x


def check_height(y, q):
    """Check the sharpness construction in Hermitian coordinates over Q.

    Exactly scaled Gaussian integers are stored as real/imaginary pairs.
    The isometry factor 1/sqrt(q) in each equation can be dropped.
    """
    d = isqrt(2*y*q + 1)
    assert d >= 2
    n = d*d
    zeros = [0]*n
    units = [[int(i == j) for i in range(n)] for j in range(n)]
    diagonals = [units[k*(d+1)] for k in range(d)]
    changes = [[a-b for a, b in zip(e, diagonals[-1])] for e in diagonals[:-1]]
    changes.append(zeros)
    # Each complex equation supplies the real and imaginary part of Tr(rho S).
    pairs = list(combinations(range(d), 2))
    operators = [(units[i*d+j], zeros) for i, j in pairs]
    operators += [(changes[i], changes[i+1]) for i in range(0, d-1, 2)]
    assert len(operators) == d*d//2 <= y*q
    operators += [(zeros, zeros)]*(y*q - len(operators))

    def trace_pair(op, state):
        s, t = op
        u, v = state
        return (sum(s[i*d+j]*u[j*d+i] - t[i*d+j]*v[j*d+i]
                    for i, j in product(range(d), repeat=2)),
                sum(s[i*d+j]*v[j*d+i] + t[i*d+j]*u[j*d+i]
                    for i, j in product(range(d), repeat=2)))

    states = [(e, zeros) for e in diagonals]
    for i, j in pairs:
        a, b = units[i*d+j], units[j*d+i]
        states.append(([x+z for x, z in zip(a, b)], zeros))
        states.append((zeros, [x-z for x, z in zip(a, b)]))
    rows = []
    for op in operators:
        rows.extend(zip(*(trace_pair(op, state) for state in states)))
    # Only the full-rank scalar survives the physical orthogonality conditions.
    assert null(rows, n) == [[1]*d + [0]*(n-d)]
    # Independent check of injectivity of A by realification.
    realified = []
    for s, t in operators:
        for i in range(d):
            a, b = s[i*d:i*d+d], t[i*d:i*d+d]
            realified += [a + [-x for x in b], b + a]
    assert len(basis(realified, 2*d)) == 2*d
    print("Height", d, "for y, q =", y, q, "forces scalar density and injective A.")


def check():
    left = right = 3
    units = null([], left*right)
    good = 0
    for mask in range(1 << (left*right)):
        k = [shear(e, left, right) for s, e in enumerate(units) if mask >> s & 1]
        rows = [{j for j in range(right) if mask >> (i*right+j) & 1}
                for i in range(left)]
        nested = all(x <= y or y <= x for x in rows for y in rows)
        for rev in (False, True):
            assert eliminate(k, left, right, rev)[0] == nested
        good += int(nested)
    print("All 512 invertibly mixed 3 by 3 masks passed, including",
          good, "nested kernels.")
    # Nested with a forbidden corner, incomparable fibres, non-product line.
    for k, expected in [([[1, 0, 0, 0]], True),
                        ([[1, 0, 0, 0], [0, 0, 0, 1]], False),
                        ([[1, 0, 0, 1]], False)]:
        assert eliminate(k, 2, 2)[0] == expected
        errors = [probe(k, 2, 2, f) for f in ((0, 1), (1, 0), (1, 1), (2, -3))]
        assert (max(errors) == 0) == expected
        print("Kernel", k, "extra intersection dimensions", errors)


if __name__ == "__main__":
    check()
    for dims in [(1, 2), (2, 1), (2, 2), (7, 1), (3, 4), (9, 2), (4, 6)]:
        check_height(*dims)
