"""Finite exact checks for peps-radial-fusion.md. Requires Python 3 and SymPy."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product

from sympy import Matrix, Rational, eye, kronecker_product as kron, sqrt, zeros


def require(test, name):
    if not test:
        raise AssertionError(name)


bits = range(2)
qutrits = range(3)
a = sqrt(2) / 8
F = [eye(3)[:, i] * (eye(3)[i, :] + sqrt(3) * eye(3)[2, :]) for i in bits]
A = [[a * kron(F[i], F[j]) for j in bits] for i in bits]
B = A[0][0] + A[1][1]
C = Matrix.diag(a, 0)
D = B * B.T

# Use output order (outer pair, inner pair). The input pairs are (l, m), (m', r).
perm = [27*l + 9*m + 3*n + r for l, r, m, n in product(qutrits, repeat=4)]
for i, j in product(bits, repeat=2):
    raw = sum((kron(A[i][k], A[k][j]) for k in bits), zeros(81))
    split = kron(A[i][j], B)
    require(raw.extract(perm, perm) == split, "horizontal equation")
    require(raw != split, "omitting the permutation must fail")
for l, i, r, j in product(bits, repeat=4):
    require(A[l][r] * A[l ^ i][r ^ j] == C[i, j] * A[l][r], "radial equation")
require(D.trace() == 1 and B**2 == a * B, "insert scale")
require(B*D*B.T == D/32 and B*D*B.T != D, "projective only")
require(B.T*B != D, "oblique insert")
require(D.extract([0, 4], [0, 4]) == Matrix([[16, 9], [9, 16]])/32, "dimer")
require(D.eigenvals() == {Rational(25, 32): 1, Rational(7, 32): 1, 0: 7}, "spectrum")
require((D**2).trace() == Rational(337, 512), "purity")

# Direct one- and two-column contractions, before changing the basis.
R2 = sum((kron(A[i][j], A[j][i]) for i, j in product(bits, repeat=2)), zeros(81))
require(R2.extract(perm, perm) == kron(B, B), "row permutation")
for n, R in enumerate((B, R2), 1):
    S = R * R.T
    require(S.trace() == 1 and S.rank() == 2**n, "Gram normalization")
    require(R*S*R.T == S/32**n, "radial eigenvalue")
    for height in range(1, 5):
        require((R**height).trace() == (2*a**height)**n, "torus amplitude")
        coeff = (S**height).trace() / Rational(25, 32)**(n*height)
        require(coeff == (1 + Rational(7, 25)**height)**n, "power sums")
print("Dimer equations, widths 1 and 2 and torus heights 1 through 4 passed")

# Optional normalization on both axes. The extra horizontal factor cancels
# under horizontal composition and is passed through on both radial outputs.
J = Matrix([[1, sqrt(31)], [0, 0]])
require(J**2 == J and J.trace() == 1, "redundant horizontal idempotent")
C2 = kron(C, J)
require((C2*C2.T).trace() == 1, "unit Hilbert-Schmidt radial insert")
for n in range(1, 6):
    require((C2**n).trace() == (C**n).trace(), "unchanged rates")
    require((J**n).trace() == 1, "unchanged periodic contractions")
for l, i, r, j, x, u, y, v in product(bits, repeat=8):
    lhs = (J[x, y]*A[l][r]) * (J[u, v]*A[l ^ i][r ^ j])
    rhs = J[x, y]*A[l][r]*C2[2*i+u, 2*j+v]
    require(lhs == rhs, "radial equation with spectator")
print("Unit-norm inserts on both axes and nonunit radial rates passed")


def mul(f, g):
    return tuple(f[i] for i in g)


group = list(permutations(range(3)))
e = group[0]
trans = [f for f in group if f != e and mul(f, f) == e]
cycles = [f for f in group if mul(f, f) != e]
require(mul(trans[0], cycles[0]) != mul(cycles[0], trans[0]), "order matters")


def s3(split):
    grades = [e]*4 + trans + cycles
    weights = [Fraction(v, 111) for v in (71, 1, 1, 1, 7, 7, 7, 8, 8)]
    transitions = [(mul(f, g), w/(6*k)) for f in group
                   for k in [2 if split and f != e else 1] for _ in range(k)
                   for g, w in zip(grades, weights)]
    counts, mass, purity = (Counter({e: 1}) for _ in range(3))
    ranks = []
    for n in range(1, 6):
        nc, nm, np = Counter(), Counter(), Counter()
        for f, (g, w) in product(group, transitions):
            fg = mul(f, g)
            nc[fg] += counts[f]
            nm[fg] += mass[f]*w
            np[fg] += purity[f]*w*w
        counts, mass, purity = nc, nm, np
        ranks.append(counts[e])
        require(6*mass[e] == 1, "ordered constraint normalization")
        if split:
            require(6*counts[e] == 99**n + 5*(-3)**n, "split rank")
        else:
            require(6*counts[e] == 54**n, "unsplit rank")
            p = sum(w*w for w in weights)
            require(36*purity[e] == p**n / 6**(n-1), "unsplit purity")
            require(p/6 > Fraction(1, 54), "full-rank flatness must fail")
    if split:
        require(ranks[1] % ranks[0] != 0, "rank obstruction")
    print("S3", "split" if split else "unsplit", "ranks", ranks[:3])


s3(True)
s3(False)
for k in range(1, 9):
    require((1 + 4**k) % (1 + 2**k) != 0, "vacuum rank obstruction")
print("Vacuum/dimer rank tests passed")

# Padded group construction. For q = 2,3 an integer polynomial in a
# primitive qth root is zero precisely when all q coefficients agree.
# In the original |j,b> basis the dilation has just one nonzero entry
# per (j,b) in eta, so all square roots cancel in the following tests.
def padded(q, grades, nums):
    n = len(group)
    weights = [Fraction(x, sum(nums)) for x in nums]
    a2 = 1 / (n * sum(1/w for w in weights))
    gamma = [w/(n*a2) for w in weights]
    kappa = sum(gamma)/q**2
    require(sum(1/g for g in gamma) == 1, "dilation scale")
    require(n*a2*sum(gamma) == n*a2*q*q*kappa == 1, "two unit inserts")
    require(q*kappa >= Fraction(1, q), "real frame completion")
    Q, labels = range(q), range(q*q)

    # sqrt(q) phi_j(r,l), represented by a phase exponent or None for zero.
    def phase(j, r, l):
        x, y = divmod(j, q)
        return (y*r) % q if l == (r+x) % q else None

    def zero_poly(c):
        return all(c[i] == c[0] for i in Q)

    for r, t in product(Q, repeat=2):
        c = Counter({0: -int(r == t)})
        for j, b in product(labels, Q):
            x, y = phase(j, r, b), phase(j, t, b)
            if x is not None and y is not None:
                c[(x-y) % q] += 1/gamma[j]
        require(zero_poly(c), "J isometric")
    for j, k in product(labels, repeat=2):
        c = Counter({0: -q*int(j == k)})
        for r, l in product(Q, repeat=2):
            x, y = phase(j, r, l), phase(k, r, l)
            if x is not None and y is not None:
                c[(y-x) % q] += 1
        require(zero_poly(c), "dual basis")
    for l, h in product(Q, repeat=2):
        c = Counter({0: -kappa*int(l == h)})
        for j, r in product(labels, Q):
            x, y = phase(j, r, l), phase(j, r, h)
            if x is not None and y is not None:
                c[(y-x) % q] += gamma[j]/q**2
        require(zero_poly(c), "K squared norm and orthogonality")

    # Check (10) by contracting the two E^* K matrices. For u=(k,b)
    # strip off sqrt(gamma[k])/q^2 on both sides. For u=(k,c), c != b,
    # both sides vanish. Keep both regular translations as separate keys.
    for r, l, k in product(Q, Q, labels):
        terms = {}
        for j, w, z in product(labels, Q, Q):
            x, y, t = phase(j, r, l), phase(j, w, z), phase(k, w, z)
            if x is not None and y is not None and t is not None:
                terms.setdefault((grades[j], grades[k]), Counter())[(x-y+t) % q] += 1
        if (x := phase(k, r, l)) is not None:
            terms.setdefault((grades[k], grades[k]), Counter())[x] -= q
        require(all(zero_poly(c) for c in terms.values()), "mixed Gram matrix")

    inv = {g: next(h for h in group if mul(g, h) == e) for g in group}
    for f, g, h in product(group, repeat=3):
        require(mul(inv[mul(f, g)], mul(f, h)) == mul(inv[g], h), "relative unitary")
    for j in labels:
        pairs = {(mul(mul(g, grades[j]), h), g) for g, h in product(group, repeat=2)}
        require(len(pairs) == n**2, "horizontal flag permutation")
    for m in range(1, 5):
        require((n**(m-1) * q**(2*m))**2 == (n*q*q)**(2*m-2)*q**4, "transfer rank")
        require(n*n*a2**m < 1, "projective rate is nonunit")
        require(n**(m-1) * n*n * a2**m * sum(gamma)**m == n, "Gram trace")
    print("Padded S3 dilation, flags and joint Gram identities passed at dimension", n*q**4)


padded(2, [e, e, trans[0], cycles[0]], [71, 1, 1, 1])
padded(3, [e]*4 + trans + cycles, [71, 1, 1, 1, 7, 7, 7, 8, 8])
