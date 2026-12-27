"""Exact diagnostics for open MPO rectangles. Requires Python 3 and SymPy.

The examples test the paper argument independently of the general Lean results.
All matrix entries are rational. Dagger equals transpose in these examples.
"""

from itertools import product
from sympy import Matrix, Rational, SparseMatrix, diag, eye, kronecker_product as kron, zeros


def unit(d, a, b):
    return SparseMatrix(d, d, {(a, b): 1})


def pair_groupoid():
    # A path 2 -> 1 has no forward return. All powers of a path
    # label are tensor powers of a single matrix unit, or zero.
    labels = [unit(2, i, j) for i, j in [(0, 0), (1, 1), (0, 1)]]
    for words, expected in [(labels, 3), (labels + [labels[-1].T], 4)]:
        assert all(a * b in words + [zeros(2)] for a, b in product(words, repeat=2))
        rows = [[x for m in (a, kron(a, a)) for x in m] for a in words]
        assert Matrix(rows).rank() == expected
    print("pair groupoid: rank 3 forward, 4 with the reverse arrow")


def unitary_exchange():
    # A controlled sign, with an extra Jordan direction on the wire.
    x, z = Matrix([[0, 1], [1, 0]]), diag(1, -1)
    jordan = Matrix([[1, 0], [1, 1]])
    v = [kron(eye(2), jordan), kron(x, jordan)]
    r = [eye(4), kron(z, eye(2))]
    start, end = Matrix([1, 0, 0, 0]), Matrix([[1, 0, 1, 0]])
    assert end * start == eye(1)
    # Only diagonal physical pairs are nonzero.
    for i, a in product(range(2), repeat=2):
        assert r[a] * v[i] == (-1)**(a * i) * v[i] * r[a]
        assert r[a] * start == start and end * v[i] == end
    preps = [start, v[0]*start, v[1]*start, v[1]*v[0]*start]
    assert Matrix.hstack(*preps).rank() == 4
    reads = Matrix.vstack(end, end*r[1])
    assert reads * r[1] == reads[[1, 0], :]
    assert (reads * Matrix.hstack(*preps)).rank() == 2
    assert v[0]**2 * start == 2*v[0]*start - start
    assert (v[0]**2 * start)[1]**2 != 2*(v[0]*start)[1]**2 - start[1]**2
    print("controlled sign: four reachable directions, two observable")


def interventions():
    # A filter retaining only constant strings. Verify the whole table
    # through three sites and three stacks, and the augmented state.
    labels = [unit(2, i, i) for i in range(2)]
    pairs, rows = [], []
    for n in range(1, 4):
        for w in product(range(2), repeat=n):
            a = eye(2)
            for i in w:
                a *= labels[i]
            rows.append([x for m in (a, kron(a, a), kron(a, a, a)) for x in m])
            pairs.append([1, a[0, 0], a[1, 1]])
    assert Matrix(rows).rank() == 2
    assert Matrix(pairs).rank() == 3
    swap = eye(4)[:, [0, 2, 1, 3]]
    for a in labels:
        assert kron(a, a) * swap == swap * kron(a, a)
    independent = kron(*labels)
    assert independent * swap != swap * independent
    # The allowed subspace can be proper. A coupling to the inactive
    # coordinate has zero compression, although it fails to commute there.
    p = diag(1, 1, 0)
    hop = unit(3, 0, 2) + unit(3, 2, 0)
    assert p * hop * p == zeros(3) and hop * p != p * hop
    print("local actions: a joint and an independent cut give different tests")


def partial_transpose(t, d):
    """Transpose the first leg of a d by d crossing."""
    out = SparseMatrix.zeros(d * d)
    for (a, b), v in t.todok().items():
        i, j = divmod(a, d)
        k, l = divmod(b, d)
        out[k * d + j, i * d + l] = v
    return out


def trace_last(t, d):
    out = SparseMatrix.zeros(t.rows // d)
    for (a, b), v in t.todok().items():
        if a % d == b % d:
            out[a // d, b // d] += v
    return out


def on_13(t, d):
    out = SparseMatrix.zeros(d**3)
    for (a, b), v in t.todok().items():
        for s in range(d):
            i, j = divmod(a, d)
            k, l = divmod(b, d)
            out[(i * d + s) * d + j, (k * d + s) * d + l] = v
    return out


def supported_inverse(x, target, source):
    """Compute the unique inverse on prescribed idempotents by pivoting."""
    cols, rows = x.rref()[1], x.T.rref()[1]
    core = x.extract(rows, cols)
    y = source[:, cols] * core.inv() * target[rows, :]
    assert x * y == target and y * x == source
    assert source * y == y == y * target
    return y


def swap_legs(t, d):
    idx = [j * d + i for i, j in product(range(d), repeat=2)]
    return SparseMatrix(t.extract(idx, idx))


def slide(a, b, d):
    """Determine the neighboring projection for two possibly different lines."""
    a13, b23 = on_13(a, d), kron(eye(d), b)
    q13, p23 = on_13(a.T * a, d), kron(eye(d), b * b.T)
    e = kron(eye(d), trace_last(b.T * b, d).inv()) * trace_last(b23.T * q13 * b23, d)
    assert e == e.T and e**2 == e
    assert a13 * p23 == kron(e, eye(d)) * a13
    assert q13 * b23 == b23 * kron(e, eye(d))
    return SparseMatrix(e)


def check_doubled(t, x, recovered, g, d):
    """Use the positive metric to test every orientation in orthonormal bases."""
    h = g.applyfunc(lambda a: a**Rational(1, 2))
    assert h**2 == g
    dual = kron(h, eye(d)) * x * kron(h.inv(), eye(d))
    both = kron(h, h) * recovered.T * kron(h.inv(), h.inv())
    assert t == swap_legs(t, d)
    tiles = [[t, swap_legs(dual, d)], [SparseMatrix(dual), SparseMatrix(both)]]
    for a, b in product(range(2), repeat=2):
        v = tiles[a][b]
        assert v == swap_legs(tiles[b][a], d)
        assert v * v.T * v == v
    # Swapping the two axes preserves this example. Check the slide
    # independently of the orientation of the crossing line.
    e = {}
    for a, b in product(range(2), repeat=2):
        e[a, b] = slide(tiles[a][0], tiles[b][0], d)
        assert e[a, b] == slide(tiles[a][1], tiles[b][1], d)
    for a, b, c in product(range(2), repeat=3):
        left = kron(e[a, b], eye(d))
        right = kron(eye(d), e[b, c])
        assert left * right == right * left


def stable_corner(t, s, p, q):
    """Test the quotient map for every matrix unit of H tensor H*.

    A double element has the form K(b) a with K(b) = L b^t L^{-1}.
    For a = E_ik, b = E_jl and diagonal weight D, the contraction is
    delta_ij (L_l / L_i) D_i E_lk. Left multiplication by the crossing
    changes only the indices (i,j), so the row test checks all k,l.
    """
    labels = list(product(range(2), repeat=2))
    ell = [s[i] / s[j] for i, j in labels]
    weight = [s[i]**2 for i, j in labels]
    d = len(labels)
    flat = Matrix([[1 / ell[i] if i == j else 0 for i, j in product(range(d), repeat=2)]])
    weighted = Matrix([[weight[i] / ell[i] if i == j else 0
                        for i, j in product(range(d), repeat=2)]])
    assert p * q == q * p and t * p == q * t
    assert t**2 == p * q == weighted.T * weighted
    assert weighted * t == weighted
    assert flat * t != flat
    # The two-step corner is a line here. Combine it with a parity phase
    # to check that a nontrivial period survives the same transient.
    parity = diag(1, 1, 1, -1)
    crossing = kron(t, parity)
    assert crossing**4 == crossing**2
    assert crossing**3 != crossing**2 and crossing**3 != crossing
    print("stable corner: weighted quotient works, unweighted fails, transient 2 and period 2")


def weighted_matrix_units():
    # A = M2 tensor M2, with coproduct inserting |s><s| between the
    # two factors. |s> = (3|00> + 4|11>)/5 gives a nontracial counit.
    s = [Rational(3, 5), Rational(4, 5)]
    assert sum(a**2 for a in s) == 1
    d = 4
    t = SparseMatrix.zeros(d**2)
    for i, j, k, l in product(range(2), repeat=4):
        t[(2 * i + j) * d + 2 * i + k, (2 * k + l) * d + 2 * j + l] = s[i] * s[l]
    p, q = t * t.T, t.T * t
    assert t * q == t and p * t == t
    e = slide(t, t, d)
    # Read the base weights from E. The counit on a diagonal matrix
    # unit of either base is the reciprocal of the corresponding weight.
    weights = [e[(a * d + 2 * a), (a * d + 2 * a)] for a in range(2)]
    assert weights == [v**2 for v in s]
    # Apply transpose after the antipode to the physical leg of P,Q.
    pd, qd = zeros(d**2), zeros(d**2)
    for a, b in product(range(2), repeat=2):
        left = kron(unit(2, a, b), eye(2))
        right = kron(eye(2), unit(2, a, b))
        pd += weights[b] * kron(right, left)
        qd += weights[a] * kron(left, right)
    assert pd != pd.T and qd != qd.T
    x = partial_transpose(t.T, d)
    y = supported_inverse(x, pd, qd)
    recovered = partial_transpose(y, d)
    g = diag(*[(s[j] / s[i])**2 for i, j in product(range(2), repeat=2)])
    assert recovered == kron(g, eye(d)) * t * kron(g.inv(), eye(d))
    assert recovered != t
    check_doubled(t, x, recovered, g, d)
    stable_corner(t, s, p, q)
    print("weighted matrix units: all orientations and the nontrivial double reversal hold")


if __name__ == "__main__":
    pair_groupoid()
    unitary_exchange()
    interventions()
    weighted_matrix_units()
