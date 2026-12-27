"""Exact checks for both equality cases in the sharpness argument."""

from itertools import product

import sympy as s

K = s.kronecker_product
var = s.symbols("t")


def char(A):
    return s.factor(A.charpoly(var).as_expr())


def realignment(T, d):
    return s.Matrix(
        d**2, d**2, lambda i, j: T[d * (i // d) + j // d, d * (i % d) + j % d]
    )


def partial_transpose(T, d):
    return s.Matrix(
        d**2, d**2, lambda i, j: T[d * (i // d) + j % d, d * (j // d) + i % d]
    )


def is_zero(A):
    return all(x.expand() == 0 for x in A)


def tr(T):
    return s.trace(T)


def checks(dim, h, sigma, q, phi, Hweight, mu):
    I = s.eye(dim)
    rank = realignment(sigma, dim).rank()
    assert rank == len(h) == q
    assert sigma == sigma.H and tr(sigma) == 1
    assert tr(sigma * sigma) == Hweight
    assert is_zero(sum((K(x, x) for x in h), s.zeros(dim**2)) - sigma)
    F = sum((K(x, x.conjugate()) for x in h), s.zeros(dim**2))
    assert F == phi
    assert s.simplify(max(abs(x) for x in F.eigenvals()) - mu) == 0
    # All virtual basis pairs, with no constraints on the local boundary operator.
    for i, j in product(range(q), repeat=2):
        two = sum((K(h[i], x, x, h[j]) for x in h), s.zeros(dim**4))
        assert is_zero(two - K(h[i], sigma, h[j]))
    # Horizontal matrix letters, transfer, trace insertion.
    V = [[K(x, y) for y in h] for x in h]
    M = [
        s.Matrix(q, q, lambda a, b, i=i, j=j: V[a][b][i, j])
        for i, j in product(range(dim**2), repeat=2)
    ]
    assert s.Matrix([list(x) for x in M]).rank() == q**2
    E = sum(M[:: dim**2 + 1], s.zeros(q))
    assert E * E == E and tr(E) == 1
    R = sum((K(x, x.conjugate()) for x in M), s.zeros(q**2))
    assert R.rank() == 1 and tr(R) == Hweight
    # One length supporting all qutrit matrix units, via words of length exactly m.
    words = [I]
    for m in range(1, 6):
        words = [u * v for u in words for v in h]
        if s.Matrix([list(x) for x in words]).rank() == dim**2:
            break
    else:
        raise ValueError("no common length")
    print(dim, "minimal common span length", m)
    # Unscaled vertical product laws from direct trace of the complex rank-one vectors.
    # The dual row is the transpose, not the conjugate transpose.
    for length in range(1, 5):
        w = s.Matrix(
            [
                tr(s.prod(h[i] for i in indices))
                for indices in product(range(q), repeat=length)
            ]
        )
        assert (w.T * w)[0].expand() == tr(sigma**length)
    vals = [tr(sigma**n) for n in (1, 2, 3)]
    assert vals[0] * vals[2] > vals[1] ** 2
    print(
        "Sigma moments",
        vals,
        "mu",
        mu,
        "strict determinant",
        vals[0] * vals[2] - vals[1] ** 2,
    )


# Qutrit
I = s.eye(3)
A = s.diag(1, -1, 0)
B = s.I * s.Matrix([[0, 1, 1], [-1, 0, 1], [-1, -1, 0]])
H = K(A, A) + K(B, B)
t = var
assert (
    s.expand(char(H) - t**3 * (t * t - 8) * (t * t - 4 * t + 2) * (t * t + 4 * t + 2))
    == 0
)
G = partial_transpose(H, 3)
assert (
    s.expand(char(G) - t**3 * (t * t - 12) * (t * t - 2 * t - 2) * (t * t + 2 * t - 2))
    == 0
)
sigma = (24 * s.eye(9) + 7 * H) / 216
assert sigma.is_positive_definite
assert min(partial_transpose(sigma, 3).eigenvals()) < 0
h = [s.sqrt(c / s.Integer(216)) * x for x, c in zip((I, A, B), (24, 7, 7))]
checks(
    3,
    h,
    sigma,
    3,
    partial_transpose(sigma, 3),
    s.Rational(893, 5832),
    (24 + 7 * s.sqrt(12)) / 216,
)
# Qubit
sigma = s.Matrix([[16, 0, 0, 9], [0, 0, 0, 0], [0, 0, 0, 0], [9, 0, 0, 16]]) / 32
assert sigma.is_positive_semidefinite
assert min(partial_transpose(sigma, 2).eigenvals()) == -s.Rational(9, 32)
h = [
    s.Matrix(
        2,
        2,
        lambda i, j, a=a, b=b: (
            s.sqrt(s.Rational(16 if a == b else 9, 32)) if i == a and j == b else 0
        ),
    )
    for a, b in product(range(2), repeat=2)
]
checks(2, h, sigma, 4, sigma, s.Rational(337, 512), s.Rational(25, 32))
