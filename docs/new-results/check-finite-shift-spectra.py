#!/usr/bin/env python3
"""Exact finite checks for finite-shift-spectra.md. Run with Python 3 and SymPy 1.14.

The inverse routine gets only the additive table of energies and residues.
Rank tests evaluate an integral cyclotomic model in a finite field. This
certifies lower bounds over the complex numbers. The matching upper bounds
come from the coefficient factorization in the note.
"""

from collections import Counter
from itertools import combinations, product
from math import isqrt, lcm

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp


def residue(v, n):
    return tuple(int(x) % n for x in v)


def plus(x, y, n):
    return tuple((a + b) % n for a, b in zip(x, y, strict=True))


def qform(h, v):
    x = sp.Matrix(v)
    return (x.T * h * x)[0]


def sector_minima(h, n):
    """Enumerate all candidates inside a *proved* coordinate bound."""
    d = h.rows
    assert h.is_symmetric() and h.is_positive_definite
    den = lcm(*(int(x.q) for x in h))
    terms = [(i, j, int(den * h[i, j])) for i in range(d) for j in range(d) if h[i, j]]

    def q(v):
        return sum(w * v[i] * v[j] for i, j, w in terms)

    upper = max(q(x) for x in product(range(-(n // 2), n - n // 2), repeat=d))
    # (x_i)^2 <= (H^{-1})_ii Q(x). Every class has a centered representative.
    limits = [isqrt(int(t * upper / den)) for t in h.inv().diagonal()]
    low = {}
    lifts = {}
    for x in product(*(range(-b, b + 1) for b in limits)):
        value = q(x)
        if value > upper:
            continue
        a = residue(x, n)
        if a not in low or value < low[a]:
            low[a], lifts[a] = value, [x]
        elif value == low[a]:
            lifts[a].append(x)
    assert len(low) == n**d
    return {a: sp.Rational(v, den) for a, v in low.items()}, lifts


def table(h, b, marking, n):
    low, lifts = sector_minima(h, n)
    labels = {a: residue(marking * sp.Matrix(a), n) for a in low}
    assert len(set(labels.values())) == len(low)
    f = {labels[a]: v for a, v in low.items()}
    t = {labels[a]: int(qform(b, a) / 2) % n for a in low}
    return f, t, {labels[a]: vv for a, vv in lifts.items()}


def columns(items):
    return sp.Matrix.hstack(*(sp.Matrix(x) for x in items))


def scan(f, n):
    """Use the sector table alone. No enumeration of lattice vectors here."""
    kept = []
    gram = sp.zeros(0)
    for a in sorted(f, key=lambda x: (f[x], x)):
        if not f[a]:
            continue
        negative = tuple(-j for j in a)
        if any(f[plus(a, b, n)] + f[plus(negative, b, n)] != 2*(f[a] + f[b])
               for b in kept):
            continue
        row = sp.Matrix(1, len(kept), [(f[plus(a, b, n)] - f[a] - f[b]) / 2 for b in kept])
        trial = gram.row_join(row.T).col_join(row.row_join(sp.Matrix([[f[a]]])))
        # Test integral membership even when the rank does not change.
        den = lcm(*(int(x.q) for x in trial))
        z = (den * trial).applyfunc(sp.Integer)
        if hermite_normal_form(z[:, :-1]) != hermite_normal_form(z):
            gram = trial
            kept.append(a)
    return kept, gram


def recover_energy(f, n):
    """Change the detected generators to a basis while retaining the labels."""
    short, gram = scan(f, n)
    base = list(gram.rref()[1])
    d = len(base)
    # Coordinates by pairing against an independent frame. Keep the integral span.
    rows = gram[base, :]
    den = lcm(*(int(x.q) for x in rows))
    z = (den * rows).applyfunc(sp.Integer)
    hnf = hermite_normal_form(z)
    coords = hnf.inv() * z
    h = (hnf.T * gram[base, base].inv() * hnf) / den**2
    # Change the reconstructed basis by integral shears before enumeration.
    # Each step strictly lowers trace(h), in a fixed denominator.
    while True:
        step = next(((i, j) for i in range(d) for j in range(d)
                     if i != j and 2*abs(h[i, j]) > h[i, i]), None)
        if step is None:
            break
        i, j = step
        move = sp.eye(d)
        move[i, j] = -sp.floor(h[i, j]/h[i, i] + sp.Rational(1, 2))
        h = move.T * h * move
        coords = move.inv() * coords
    assert coords.T * h * coords == gram
    assert all(x.is_Integer for x in coords)
    # Smith reduction supplies an integral right inverse for all n, even composite.
    diag, left, right = smith_normal_decomp(coords, domain=sp.ZZ)
    assert diag[:, :d] == sp.eye(d)
    section = right[:, :d] * left
    assert coords * section == sp.eye(d)
    marking = (columns(short) * section).applyfunc(lambda x: x % n)
    assert all(residue(marking * coords[:, j], n) == a for j, a in enumerate(short))
    return h, marking, short, base, coords


def reconstruct(f, phase, n):
    """Recover H, B and the labels on an integral basis from the two tables."""
    h, marking, short, base, coords = recover_energy(f, n)
    d = h.rows
    # The pairing sends a short vector to a short vector in the dual lattice.
    # Its class is known from polarization of the Dehn-twist residues.
    labels = [residue(marking[:, k], n) for k in range(d)]
    _, dual = sector_minima(h.inv(), n)

    def dual_lift(a):
        y = tuple((phase[plus(a, t, n)] - phase[t] - phase[a]) % n for t in labels)
        assert len(dual[y]) == 1
        return dual[y][0]

    b = columns(dual_lift(short[j]) for j in base) * coords[:, base].inv()
    assert b == b.T and abs(b.det()) == 1 and all(x.is_Integer for x in b)
    assert all(int(x) % 2 == 0 for x in b.diagonal())
    assert b * h.inv() * b == h
    assert table(h, b, marking, n)[:2] == (f, phase)
    return h, b, marking, short, base, coords


def torus(g, theta):
    """Charges (m,w), energy (m-theta w)^t g^{-1}(m-theta w) + w^t g w."""
    d = g.rows
    assert g.is_positive_definite and theta == -theta.T
    ident, zero = sp.eye(d), sp.zeros(d)
    change = ident.row_join(-theta).col_join(zero.row_join(ident))
    h = change.T * sp.diag(g.inv(), g) * change
    b = zero.row_join(ident).col_join(ident.row_join(zero))
    assert b * h.inv() * b == h
    return h, b


def check_energy(h, n, expected):
    f, lifts = sector_minima(h, n)
    hh, m, short, base, coords = recover_energy(f, n)
    assert len(short) == expected
    iso = columns(lifts[short[i]][0] for i in base) * coords[:, base].inv()
    assert abs(iso.det()) == 1 and all(x.is_Integer for x in iso)
    assert iso.T * h * iso == hh
    assert all(int(x) % n == 0 for x in iso - m)
    assert all(iso * coords[:, i] == sp.Matrix(lifts[a][0]) for i, a in enumerate(short))
    print("rank", h.rows, "n =", n, "retained", len(short), "energies", [f[a] for a in short])


def check_inverse(n):
    half = sp.Rational(1, 2)
    for name, g, theta in [
        ("circle", sp.Matrix([[2]]), sp.zeros(1)),
        ("square", sp.eye(2), sp.zeros(2)),
        ("oblique", sp.Matrix([[3 * half, half], [half, 1]]),
         sp.Matrix([[0, half], [-half, 0]])),
    ]:
        h, b = torus(g, theta)
        d = h.rows
        # Hide the input basis, including the momentum/winding split.
        marking = sp.eye(d)
        for i in range(d):
            k = (i + 1) % d
            marking[i, :] += (i + 1) * marking[k, :]
        f, t, lifts = table(h, b, marking, n)
        hh, bb, m, short, base, coords = reconstruct(f, t, n)
        assert all(len(lifts[a]) == 1 for a in short)
        iso = columns(lifts[short[i]][0] for i in base) * coords[:, base].inv()
        assert abs(iso.det()) == 1 and all(x.is_Integer for x in iso)
        assert iso.T * h * iso == hh and iso.T * b * iso == bb
        assert all(int(x) % n == 0 for x in marking * iso - m)
        assert all(iso * coords[:, i] == sp.Matrix(lifts[a][0]) for i, a in enumerate(short))
        print(name, "n =", n, "sectors", len(f), "kept", len(short),
              "largest tie", max(map(len, lifts.values())), "joint isometry OK")
    h, b = torus(sp.Matrix([[2]]), sp.zeros(1))
    f, t, _ = table(h, b, sp.eye(2), n)
    assert [f[a] for a in [(1, 0), (0, 1), (1, 1)]] == [half, 2, 5 * half]
    assert t[1, 1] == 1
    h3, _ = torus(sp.Matrix([[3]]), sp.zeros(1))
    f3, t3, _ = table(h3, b, sp.eye(2), n)
    assert t == t3 and min(set(f3.values()) - {0}) == sp.Rational(1, 3)


def check_assumptions():
    half = sp.Rational(1, 2)
    l = sp.eye(5)
    l[:, -1] = sp.ones(5, 1) * half
    check_energy(l.T * l, 3, 6)
    check_energy(sp.Matrix([[2, 1], [1, 2]]), 6, 2)
    b = sp.Matrix([[0, 1], [1, 0]])
    # Same residue and energies after dropping ONE compatibility condition.
    u = sp.Matrix([[0, 1], [1, 8]])
    assert abs(u.det()) == 1 and u * u != sp.eye(2)
    assert table(sp.eye(2), u, sp.eye(2), 4)[:2] == table(sp.eye(2), b, sp.eye(2), 4)[:2]
    for v in (2*b, -2*b):
        assert v * (2 * sp.eye(2)).inv() * v == 2 * sp.eye(2) and abs(v.det()) == 4
    assert table(2 * sp.eye(2), 2*b, sp.eye(2), 4)[:2] == table(2 * sp.eye(2), -2*b, sp.eye(2), 4)[:2]
    print("both independence controls OK")



def independent(vectors, prime):
    """Indices of independent vectors, over a prime field."""
    basis = {}
    for k, v in enumerate(vectors):
        row = [int(e) % prime for e in v]
        for i, pivot in basis.items():
            if row[i]:
                row = [(x - row[i] * y) % prime for x, y in zip(row, pivot, strict=True)]
        j = next((i for i, x in enumerate(row) if x), None)
        if j is not None:
            inv = pow(row[j], -1, prime)
            basis[j] = [(x * inv) % prime for x in row]
            yield k


def field(n):
    prime = next(p for p in range(2, 5000) if (p - 1) % (n*n) == 0 and sp.isprime(p))
    root = pow(int(sp.primitive_root(prime)), (prime - 1) // (n*n), prime)
    assert sp.n_order(root, prime) == n*n
    return prime, [pow(root, k, prime) for k in range(n*n)]


def open_entry(word, a, b, p, v, n):
    """The single surviving virtual path. Return output word and phase exponent."""
    assert p == word[0][0]
    out, exponent = [], 0
    for i, (clock, r) in enumerate(word):
        q = word[i+1][0] if i+1 < len(word) else v
        out.append(((clock + b) % n, r))
        exponent += a * ((q - clock) % n + n * r)
    return tuple(out), exponent % (n*n)


def check_open(n):
    prime, zeta = field(n)
    alphabet = list(product(range(n), repeat=2))
    # All b blocks have the same rank. Fix the first clock using a uniform
    # change of clock origin and use b=0. Each free right endpoint is tested.
    # In two layers we need only the subset with first shift zero.
    def row(word):
        first = []
        for a, v in alphabet:
            out, j = open_entry(word, a, 0, 0, v, n)
            assert out == word
            first.append(zeta[j])
        return first, [x*y % prime for x, y in product(first, repeat=2)]

    rows = []
    ranks = []
    for length in (1, 2):
        rows.extend(row(w) for w in product(alphabet, repeat=length) if w[0][0] == 0)
        ranks.append(tuple(n*n*len(list(independent((r[k] for r in rows), prime)))
                           for k in (0, 1)))
    assert ranks == [(n**3, n**3), (n*n*(1 + n*(n-1)), n**4)]
    print("open ranks n =", n, "mod", prime, ranks)

    def phase(word, a):
        return open_entry(word, a, 0, word[0][0], word[0][0], n)[1]

    # Close a ring and compare with the open string on the bond 0 -> 1.
    for w in product(alphabet, repeat=2):
        for a, b in alphabet:
            shifted = tuple(((c + b) % n, r) for c, r in w)
            assert phase(w, a) == phase(shifted, a)
            assert (n * phase(w, a)) % (n*n) == 0
            j = open_entry(w[:1], a, 0, w[0][0], w[1][0], n)[1]
            k = open_entry(w[:1], a, 0, w[0][0], shifted[1][0], n)[1]
            assert (n * (k - j - a*b)) % (n*n) == 0
    print("open endpoint and periodic phase laws OK")


def cyclotomic(n):
    """Integer coordinates of zeta_n^j on the power basis, j mod n."""
    x = sp.Symbol("x")
    phi = sp.Poly(sp.cyclotomic_poly(n, x), x)
    powers = [sp.Poly(x**i, x).rem(phi) for i in range(n)]
    return [tuple(int(p.nth(i)) for i in range(phi.degree())) for p in powers]


def check_modular(n):
    """Compare S, T and T^n on every coset coefficient over Z[zeta_(n*n)]."""
    nn = n*n
    z = cyclotomic(nn)
    zero = (0,) * len(z[0])
    labels = list(product(range(n), repeat=2))
    bulk = list(product(range(nn), repeat=2))

    def pair(a, b):
        return a[0]*b[1] + a[1]*b[0]

    def vadd(a, b):
        return tuple(j+k for j, k in zip(a, b, strict=True))

    for a in labels:
        support = [x for x in bulk if residue(x, n) == a]
        for x in support:
            assert (x[0]*x[1] - a[0]*a[1]) % n == 0
        for b in labels:
            for x in support:
                assert z[(pair(b, x) + x[0]*x[1]) % nn] == z[
                    (pair(plus(b, a, nn), x) - a[0]*a[1]) % nn]
            for y in bulk:
                actual = zero
                for x in support:
                    actual = vadd(actual, z[(pair(b, x) - pair(x, y)) % nn])
                phase = z[(pair(a, b) - pair(a, y)) % nn]
                expected = tuple(nn*v for v in phase) if residue(y, n) == b else zero
                assert actual == expected
    print("S, T and T^n coefficient laws over Z[zeta_%d] OK" % nn)


def check_transfer(n):
    """Twine finite rational eigenvalues, then recover each nonzero spectrum."""
    labels = list(product(range(n), repeat=2))
    z = cyclotomic(n)
    zero = (0,) * len(z[0])
    one = z[0]
    low, _ = sector_minima(sp.diag(sp.Rational(1, 2), 2), n)

    def pair(a, b):
        return a[0]*b[1] + a[1]*b[0]

    # Eigenvalues 2^(-2Q) with an excited copy in every sector.
    roots = {a: [sp.Rational(1, 2)**(int(2*q) + j)
                 for j in ([0, 2, 2] if a[0] == 1 else [0, 2])] for a, q in low.items()}
    k = max(map(len, roots.values()))
    x = sp.Symbol("x")
    twined = {}
    for b in labels:
        for m in range(1, k + 1):
            # Formal sum in the group ring, before evaluating zeta_n.
            c = [0] * n
            for a in labels:
                c[pair(a, b) % n] += sum(t**m for t in roots[a])
            twined[b, m] = c
    for a in labels:
        elementary = [1]
        moments = {}
        for m in range(1, k + 1):
            coefficient = list(zero)
            for b in labels:
                for j, c in enumerate(twined[b, m]):
                    rotation = z[(j-pair(a, b)) % n]
                    for r, u in enumerate(rotation):
                        coefficient[r] += u*c
            assert tuple(coefficient[i] for i in range(1, len(one))) == zero[1:]
            moments[m] = coefficient[0]/len(labels)
            elementary.append(sum((-1)**(j-1)*elementary[m-j]*moments[j]
                                  for j in range(1, m+1)) / m)
        poly = sum((-1)**j*e*x**(k-j) for j, e in enumerate(elementary))
        recovered = sp.roots(poly, x)
        recovered.pop(0, None)
        assert Counter(recovered) == Counter(roots[a])
        assert max(recovered) == sp.Rational(1, 2)**int(2*low[a])
    # K - 1 moments can agree on positive spectra with different maxima.
    assert sum([1, 4]) == sum([2, 3]) and max([1, 4]) != max([2, 3])
    print("charge projection and", k, "moments, n =", n, "OK")


def check_bulk_map(b, c, alpha, n):
    """Lift the flux map alpha to a marked isometry, including at even level."""
    assert sp.gcd(int(alpha.det()), n) == 1
    delta = (b - alpha.T * c * alpha) / n
    assert all(x.is_Integer for x in delta)
    assert all(int(x) % 2 == 0 for x in delta.diagonal())
    upper = sp.Matrix(delta.rows, delta.cols,
                      lambda i, j: delta[i, j] if i < j else delta[i, i]/2 if i == j else 0)
    lifted = alpha * (sp.eye(b.rows) + n*b.inv()*upper)
    assert all(x.is_Integer and x % n == 0 for x in lifted - alpha)
    assert sp.gcd(int(lifted.det()), n*n) == 1
    test = (b - lifted.T*c*lifted)/(n*n)
    assert all(x.is_Integer for x in test)
    assert all(int(x) % 2 == 0 for x in test.diagonal())
    return lifted


def d_plus(k):
    """A basis for D_k^+ in Euclidean coordinates and its roots, scaled by 2."""
    assert k in (8, 16)
    basis = sp.eye(k)
    basis[:, 0] = sp.ones(k, 1)/2
    for i in range(1, k-1):
        basis[i+1, i] = -1
    basis[k-2, k-1] = 1
    gram = basis.T * basis
    assert gram.det() == 1 and all(x.is_Integer for x in gram)
    assert all(int(x) % 2 == 0 for x in gram.diagonal())
    roots = []
    for i, j in combinations(range(k), 2):
        for u, v in product((-2, 2), repeat=2):
            root = [0]*k
            root[i], root[j] = u, v
            roots.append(tuple(root))
    # A vector in the shifted half-integral coset has norm squared >= k/4.
    if k == 8:
        roots.extend(v for v in product((-1, 1), repeat=8) if sum(v) % 4 == 0)
    assert len(roots) == 30*k and sp.Matrix(roots).rank() == k
    # The nonorthogonality graph of the roots is connected.
    todo = [roots[0]]
    remaining = set(roots[1:])
    while todo and remaining:
        x = todo.pop()
        adj = {y for y in remaining if sum(a*b for a, b in zip(x, y, strict=True))}
        todo.extend(adj)
        remaining -= adj
    assert not remaining
    return gram


def check_counterexample():
    x, y = sp.symbols("x y")
    theta8 = ((x+y)**2+x**2+y**2)/2
    theta16 = ((x+y)**4+x**4+y**4)/2
    assert sp.expand(theta8**2-theta16) == 0  # Jacobi, with x=theta2^4 and y=theta4^4
    e8 = d_plus(8)
    u, v = sp.diag(e8, e8), d_plus(16)
    half, third = sp.Rational(1, 2), sp.Rational(1, 3)
    h, b = torus(sp.Matrix([[2, half], [half, 3]]), sp.Matrix([[0, third], [-third, 0]]))
    assert 414*h == sp.Matrix([[216, -36, -12, -72], [-36, 144, 48, 12],
                               [-12, 48, 844, 211], [-72, 12, 211, 1266]])
    bounds = [isqrt(int(q*max(h.diagonal()))) for q in h.inv().diagonal()]
    assert bounds == [2, 3, 1, 1] and all(h)
    lengths = Counter(qform(h, z) for z in product(*(range(-r, r+1) for r in bounds)))
    assert lengths.total() == 315 and not lengths[2]
    assert all(lengths[t] == 2 for t in h.diagonal())
    energy = sp.diag(u, v, h)
    s, t = sp.diag(u, -v, b), sp.diag(-u, v, b)
    for spin in (s, t):
        assert abs(spin.det()) == 1 and spin * energy.inv() * spin == energy
    check_bulk_map(s, t, sp.eye(36), 2)
    assert (s[1, 1] // 2) % 3 == 1 and (t[1, 1] // 2) % 3 == 2
    plane = sp.Matrix([[0, 1], [1, 0]])
    for n in (3, 4, 6):
        check_bulk_map(plane, plane, (n-1)*sp.eye(2), n)
    print("c=18, E8+E8 vs D16, all 315 spectator candidates and marked bulk lifts OK")


def check_stability():
    # A very elongated circle. Evaluate the four costs analytically to avoid
    # a large enumeration. The worst change is at the winding label.
    radius = sp.Rational(1000)
    eps = sp.Rational(1, 10**12)
    m, upper = 1/(radius+eps), radius+eps + 1/(radius+eps)
    eta = 54*eps/m
    assert eta*upper < m
    h, b = torus(sp.Matrix([[radius]]), sp.zeros(1))
    hh, bb = torus(sp.Matrix([[radius+eps]]), sp.zeros(1))
    assert b == bb and (hh-(1-eta)*h).is_positive_definite
    assert ((1+eta)*h-hh).is_positive_definite
    assert max(abs(qform(h-hh, z)) for z in product((0, 1), repeat=2)) == eps
    print("R^2 = 1000, error 10^-12, certified stability bound OK")


def check_minimal_models():
    """Exact character-level controls in Chatterjee--Ji--Wen §IV."""
    def kac(p):
        return {sp.Rational(((p+1)*r - p*s)**2 - 1, 4*p*(p+1)): (r, s)
                for r in range(1, p) for s in range(1, p+1) if (p+1)*r > p*s}

    def fibers(a, b):
        # Pair left and right lists at a common spectator index.
        return [Counter((sp.Rational(x), sp.Rational(y))
                        for xs, ys in zip(left, right, strict=True)
                        for x in xs for y in ys)
                for left, right in [(a, a), (b, a), (a, b), (b, b)]]

    def covariant(p, vectors, ising=False):
        labels = kac(p)
        pairs = list(product(labels, repeat=2))
        assert len(labels) == p*(p-1)//2
        order = 2*p*(p+1)
        z = cyclotomic(order)

        def s_terms(x, y):
            # Omit -1/sqrt(2*p*(p+1)). The product of two S entries
            # restores the scalar 1/order. Entries are all real.
            r, s = labels[x]
            u, v = labels[y]
            sign = (-1)**((r+s)*(u+v))
            return [(a*(p+1)*r*u+b*p*s*v, sign*a*b)
                    for a, b in product((1, -1), repeat=2)]

        s = {(x, y): s_terms(x, y) for x, y in pairs}
        if ising:
            target = [[1, 1, 1, 1], [1, 1, -1, -1],
                      [1, -1, 1, -1], [1, -1, -1, 1]]
            coeff = [[(order//2*v, 0) for v in row] for row in target]
            spins = [0, 0, 0, sp.Rational(1, 2)]
        else:
            # Double Fibonacci: S_fib x S_fib. Use phi^2 = 1+phi.
            phi = sp.Symbol("p")
            sf = sp.Matrix([[1, phi], [phi, -1]])
            target = sp.kronecker_product(sf, sf)
            # (phi+2)^(-1)=(3-phi)/5.
            def reduce(v):
                d = sp.Poly((3-phi)*(order//5)*v, phi).rem(sp.Poly(phi**2-phi-1, phi))
                return int(d.nth(0)), int(d.nth(1))
            coeff = [[reduce(v) for v in row] for row in target.tolist()]
            spins = [0, sp.Rational(2, 5), sp.Rational(3, 5), 0]

        for i, src in enumerate(vectors):
            assert all((x-y) % 1 == spins[i] for x, y in src)
            for a, b in pairs:
                ct = Counter()
                for (x, y), m in src.items():
                    for (e, u), (f, v) in product(s[x, a], s[y, b]):
                        ct[(e+f) % order] += u*v*m
                for j, dst in enumerate(vectors):
                    u, v = coeff[i][j]
                    count = dst[a, b]
                    ct[0] -= (u+v)*count
                    if v:
                        # phi = 1 + zeta_5 + zeta_5^-1
                        ct[order//5] -= v*count
                        ct[-order//5 % order] -= v*count
                assert all(sum(c*z[k][j] for k, c in ct.items()) == 0 for j in range(len(z[0])))
        return sp.Matrix([[v[pair] for pair in pairs] for v in vectors]).rank()

    h, sig = sp.Rational(1, 2), sp.Rational(1, 16)
    ising = [Counter([(0, 0), (h, h)]), Counter([(sig, sig)]),
             Counter([(sig, sig)]), Counter([(0, h), (h, 0)])]
    assert covariant(3, ising, ising=True) == 3 and ising[1] == ising[2]
    tri = fibers([[0], ["3/2"], ["7/16"]], [["3/5"], ["1/10"], ["3/80"]])
    tri[1], tri[2] = tri[2], tri[1]
    potts = fibers([[0, 3], ["2/3"], ["2/3"]], [["2/5", "7/5"], ["1/15"], ["1/15"]])
    tetra = fibers([[0], ["1/8"], ["2/3"], ["13/8"], [3]],
                   [["7/5"], ["21/40"], ["1/15"], ["1/40"], ["2/5"]])
    for label, p, cols, lowest in [("tricritical", 4, tri, "7/8"),
                                   ("Potts", 5, potts, "4/3"),
                                   ("tetracritical", 5, tetra, "1/4")]:
        assert covariant(p, cols) == 4
        assert min(x+y for x, y in cols[0] if x+y > 0) == sp.Rational(lowest)
        full = cols[0] + cols[3]
        if label == "Potts":
            assert full[sp.Rational(1, 15), sp.Rational(1, 15)] == 2 and full[0, 3] == 1
        else:
            assert full == Counter((x, x) for x in kac(p))
    print("CJW (32), (94), (96), (98): exact minimal-model S,T and boundary pairings OK")


def check_vertices():
    """Work in turns. Test the link lift, phases and the exact Fourier coefficient."""
    theta = sp.Matrix([[0, sp.Rational(1, 3)], [-sp.Rational(1, 3), 0]])
    eye = list(sp.eye(2).columnspace())
    zero = sp.zeros(2, 1)
    # Bilinearity reduces the commutator to the four basis vectors.
    charges = [(v, zero) for v in eye] + [(zero, v) for v in eye]
    for size in (4, 5, 6):
        hp = sp.Rational(size-1, 2*size)

        def profile(j):
            b = hp - sp.Rational(j, size)
            return [int(k > j) - sp.Rational(k, size) - b for k in range(size)]

        sites = range(size)
        r = [profile(j) for j in sites]
        powers = cyclotomic(size)
        for j, a in enumerate(r):
            assert sum(a) == 0
            assert all(a[(k+1) % size] - a[k] == int(j == k) - sp.Rational(1, size)
                       for k in sites)
            # (exp(-i theta)-1) sum_l rho_l exp(i theta l) = 2 pi exp(i theta j).
            for k in range(1, size):
                for t in range(len(powers[0])):
                    assert sum((powers[(k*(l-1)) % size][t] - powers[(k*l) % size][t])*a[l]
                               for l in sites) == powers[k*j % size][t]

        def phase(x, j, y, l):
            # Commuting the oscillator Weyl operators contributes alpha_x.delta_y.
            m, w = x
            p, v = y
            zero_mode = -hp*p.dot(w) + sp.Rational(j, size)*(p.dot(w)+m.dot(v))
            oscillator = m.dot(v)*r[l][j] - (theta*w).dot(v)*(
                r[l][j]+r[l][(j+1) % size])/2
            return zero_mode + oscillator

        for x, y in product(charges, repeat=2):
            for j, l in product(sites, repeat=2):
                assert (phase(x, j, y, l) - phase(y, l, x, j)) % 1 == 0
        # The two contributions are not separately trivial.
        assert phase(charges[0], 0, charges[2], 1) % 1 != 0
    print("local vertices: Fourier profiles and cancellation of cocycle and oscillator phases OK")


def check_responses(n):
    # Matrix units |a><b| acquire phase psi(a-b). The final row and
    # column below are outside the support. A zero response is rejected.
    for matrix, expected in [
        ({(1, 0), (2, 1), (0, n)}, {1}),
        ({(1, 0), (0, 1), (n, n)}, {1, n-1}),
        ({(n, 0)}, set()),
    ]:
        actual = {(a-b) % n for a, b in matrix if max(a, b) < n}
        assert actual == expected
        for k in range(n):
            active = [(a, b) for a, b in matrix if max(a, b) < n]
            assert (actual == {k}) == (bool(active) and
                                       all((a-b-k) % n == 0 for a, b in active))
    # The right endpoint after n powers is Y(c)=exp(2 pi i m c/n).
    # In D=(W_m U_{-w}), the winding factor W_m is diagonal.
    for m, w, c in product(range(n), repeat=3):
        assert (m*c - m*((c-w) % n) - m*w) % n == 0
    # A set of marginal responses can miss a joint component.
    a = set(product(range(2), repeat=2))
    smaller = a-{(0, 0)}
    for p, q in a:
        def phases(charges):
            return {(p*x + q*y) % 2 for x, y in charges}

        assert phases(a) == phases(smaller)
    # The Fourier sum of conjugations counts each component separately.
    for u, v in a:
        assert sum((-1)**(p*(x-u)+q*(y-v)) for x, y in smaller for p, q in a) == (
            4 if (u, v) in smaller else 0)

    print("supported endpoint responses n =", n, "OK")


def check_common_sectors():
    # Two circles with a shared index-two sector and different full spectra.
    h, b = torus(sp.Matrix([[2]]), sp.zeros(1))
    k, _ = torus(sp.Matrix([[8]]), sp.zeros(1))
    p, q = sp.diag(1, 2), sp.diag(2, 1)
    assert p.T*h*p == q.T*k*q and p.T*b*p == q.T*b*q
    assert p.det() == q.det() == 2 and min(h.diagonal()) != min(k.diagonal())
    # A determinant square class cannot decide the two-dimensional test.
    assert sp.det(3*sp.eye(2)) == 9
    assert [(a, b) for a, b in product(range(3), repeat=2)
            if (a*a+b*b) % 3 == 0] == [(0, 0)]
    # Diagonal chiral frame, with nonzero rational antisymmetric background.
    half, third = sp.Rational(1, 2), sp.Rational(1, 3)
    g = sp.Matrix([[2, half], [half, 3]])
    theta = sp.Matrix([[0, third], [-third, 0]])
    for r in (theta, sp.zeros(2)):
        h, b = torus(g, r)
        u = g.inv().row_join(-g.inv()*r)
        w = sp.zeros(2).row_join(sp.eye(2))
        frame = (u+w).col_join(u-w)/2
        assert frame.T*sp.diag(2*g, 2*g)*frame == h
        assert frame.T*sp.diag(2*g, -2*g)*frame == b
    print("common finite-index sectors, determinant obstruction and chiral frames OK")


def check_chiral():
    # The circle with squared radius r has chiral generator (r,1) and norm 2r.
    def marked(r, n):
        return {(r*k % (n*n), k) for k in range(n*n)}

    def read(r, n):
        lifts = {}
        for m, w in marked(r, n):
            a = (m % n, w % n)
            lifts.setdefault(a, set()).add(m*w % (n*n))

        def t(a):
            return a[0]*a[1] % n

        rad = {a for a in lifts if all((t(plus(a, b, n))-t(a)-t(b)) % n == 0
                                      for b in lifts)}
        assert rad == {a for a, phases in lifts.items() if len(phases) == 1}
        # Independent discriminant convention k/(2r), twist k^2/(4r).
        torsion = {k for k in range(2*r) if n*k % (2*r) == 0}
        expected = {}
        for k in torsion:
            j = n*k//(2*r)
            expected[(r*j % n, j % n)] = sp.Rational(k*k, 4*r) % 1
        got = {a: sp.Rational(next(iter(lifts[a])), n*n) for a in rad}
        assert got == expected
        return got

    primes = (2, 3, 5)
    for r in (1, 2, 3, 5, 6, 8, 9, 12):
        for n in (2, 3, 4, 5, 6, 8, 9, 12, 16, 24):
            found = read(r, n)
            if n % (2*r) == 0:
                assert len(found) == 2*r
            if any(n == p**k for p in primes for k in range(1, 6)):
                radical = [a for a in found if all(
                    (found[plus(a, b, n)]-found[a]-found[b]) % 1 == 0 for b in found)]
                assert (len(radical) == 1) == (sp.gcd(2*r // len(found), n) == 1)
    assert read(2, 4) == {(0, 0): 0, (2, 1): sp.Rational(1, 8),
                          (0, 2): sp.Rational(1, 2), (2, 3): sp.Rational(1, 8)}
    for levels in [(2, 3, 4), (3, 5, 7)]:
        big = lcm(*levels)
        other = 1+big*big
        assert isqrt(other)**2 != other
        for n in levels:
            assert marked(1, n) == marked(other, n)
            assert marked(-1, n) == marked(-other, n)
    print("chiral marks, radical, ordinary spin, prime stopping and hidden primes OK")


def check_junctions(n):
    """Additive exponents modulo n^2. Their exponentials have order dividing n^2."""
    nn = n*n
    flux = list(product(range(n), repeat=2))
    bulk = list(product(range(nn), repeat=2))

    def carry(b, c):
        return (b[0]+c[0])//n

    def omega(a, b, c):
        return n*a[1]*carry(b, c) % nn

    def row(x, b):
        return (x[0]*b[1]+x[1]*b[0]-(x[0] % n)*b[1]) % nn

    def patch(word, a):
        clocks = word[::2]
        links = word[1::2]
        e = n*sum(links) + sum((q-p) % n for p, q in zip(clocks[:-1], clocks[1:], strict=True))
        out = tuple((x-a[1]) % n if i % 2 == 0 else x for i, x in enumerate(word))
        return out, a[0]*e % nn

    for length in (1, 2):
        for word in product(range(n), repeat=2*length):
            for a, b in product(flux, repeat=2):
                middle, p = patch(word, b)
                out, q = patch(middle, a)
                target, r = patch(word, plus(a, b, n))
                assert out == target
                assert (p+q-r-n*carry(a, b)*(out[-2]-out[0])) % nn == 0
                # Commute the translation P_b through the right clock endpoint.
                for u in (0, 1):
                    assert n*u*(word[-2]-middle[-2]-b[1]) % nn == 0

    # Closing the last bond gives an honest group action; the open
    # operators above acquire endpoint factors. The signal part of a
    # one-site primary raises a link and multiplies by a clock character.
    def close(word, a):
        out, phase = patch(word, a)
        return out, (phase + a[0]*((word[0]-word[-2]) % n)) % nn

    def primary(word, x):
        out = (word[0], (word[1]+x[1]) % n) + word[2:]
        return out, n*x[0]*word[0] % nn

    failed = False
    for word, a in product(product(range(n), repeat=4), flux):
        mid, p = close(word, a)
        for x in flux:
            result, q = close(mid, x)
            expected, r = close(word, plus(a, x, n))
            assert result == expected and (p+q-r) % nn == 0
            if not failed:
                w1, t1 = patch(word, a)
                _, t2 = patch(w1, x)
                _, t3 = patch(word, plus(a, x, n))
                failed = (t1+t2-t3) % nn != 0
            left, v = primary(mid, x)
            changed, w = primary(word, x)
            right, z = close(changed, a)
            assert left == right
            assert (w+z-p-v-n*(x[0]*a[1]+x[1]*a[0])) % nn == 0
    assert failed

    for a, b, c, d in product(flux, repeat=4):
        assert (omega(a, b, c)+omega(a, plus(b, c, n), d)+omega(b, c, d)
                -omega(plus(a, b, n), c, d)-omega(a, b, plus(c, d, n))) % nn == 0
    for a in flux:
        rows = set()
        for x in bulk:
            if residue(x, n) != a:
                continue
            rows.add((row(x, (1, 0)), row(x, (0, 1))))
            assert row(x, a) == x[0]*x[1] % nn
            for b in flux:
                # Convert to the symmetric time-insertion convention.
                assert (row(x, b)+a[0]*b[1]-x[0]*b[1]-x[1]*b[0]) % nn == 0
                for c in flux:
                    assert (row(x, b)+row(x, c)-row(x, plus(b, c, n))
                            -omega(a, b, c)) % nn == 0
                    assert omega(b, c, a) == omega(b, a, c)
        # Taking the two generators n times forces these residue classes.
        possible = {(i, j) for i, j in product(range(nn), repeat=2)
                    if i % n == a[1] and j % n == 0}
        assert rows == possible and len(rows) == nn
    for x, y in product(bulk, repeat=2):
        assert (row(x, residue(y, n))+row(y, residue(x, n))
                -x[0]*y[1]-x[1]*y[0]) % nn == 0
    assert omega((0, 1), (n-1, 0), (1, 0)) == n
    print("open patch, cocycle, projective characters, spins and braiding n =", n, "OK")


def check_probes():
    """Sharp upper certificates, the orientation check, and the hidden gluing."""
    from sympy.ntheory.modular import crt

    def combine(levels, matrices):
        # Entrywise reduction of rational matrices with denominators units at that prime.
        def reduce(a, m):
            return int(a.p)*pow(int(a.q), -1, m) % m

        def one(i, j):
            data = [reduce(f[i, j], m) for f, m in zip(matrices, levels, strict=True)]
            return int(crt(levels, data)[0])

        return sp.Matrix(*matrices[0].shape, one)

    def normal(b, cols):
        v = sp.Matrix([(-1)**(i+b.rows-1)*cols.extract([j for j in range(b.rows) if j != i], range(b.rows-1)).det()
                       for i in range(b.rows)])
        return b.inv()*v

    def marked(f, b, c, n):
        assert sp.gcd(f.det(), n) == 1
        err = f.T*c*f-b
        assert all(a % n == 0 for a in err)
        assert all(a % (2*n) == 0 for a in err.diagonal())

    def certify(g, theta):
        h, b = torus(g, theta)
        d = g.rows
        scale = lcm(*(int(a.q) for a in g), *(int(a.q) for a in theta))
        left = (g+theta).col_join(sp.eye(d))
        right = (theta-g).col_join(sp.eye(d))
        p = scale*left.row_join(right[:, :d-1])
        z = normal(b, p)
        x = p.row_join(z)
        assert z.T*b*z == -(z.T*h*z)
        assert (z.T*b*z)[0] == (p.T*b*p).det()/b.det()
        assert all(qform(h, c) == abs(qform(b, c)) for c in p.columnspace())
        index = abs(int(x.det()))
        peak = max(int(qform(h, c)) for c in p.columnspace())
        n = index*max(3, 1+(2*peak)//index)
        e = sp.eye(2*d)
        e[0, 1], e[0, 0] = 7, -1
        k, c = e.inv().T*h*e.inv(), e.inv().T*b*e.inv()
        f = e + n*sp.ones(2*d)
        marked(f, b, c, n)
        q = e*p
        zp = normal(c, q)
        assert zp == -e*z
        y = q.row_join(-zp)
        assert all(a % n == 0 for a in y-f*x)
        assert y*x.inv() == e and e.T*k*e == h

    certify(sp.Matrix([[2]]), sp.zeros(1))
    half, third = sp.Rational(1, 2), sp.Rational(1, 3)
    certify(sp.Matrix([[2, half], [half, 3]]), sp.Matrix([[0, third], [-third, 0]]))
    certify(sp.diag(2, 3, 5), sp.zeros(3))

    # Different signs at 3 and 5, squared radii 15 and 5/3.
    n = 81*25
    f = combine([81, 25], [sp.Matrix([[0, 5], [sp.Rational(1, 5), 0]]),
                            sp.diag(third, 3)])
    h, b = torus(sp.Matrix([[15]]), sp.zeros(1))
    k, c = torus(sp.Matrix([[sp.Rational(5, 3)]]), sp.zeros(1))
    marked(f, b, c, n)
    assert f.det() % n not in (1, n-1)
    assert all(a % n == 0 for a in f*sp.Matrix([15, 1])-sp.Matrix([5, 3]))
    assert qform(h, (15, 1)) == qform(k, (5, 3)) == 30

    # Two unseen right directions, d=2 at squared radius 9.
    eye, zero = sp.eye(2), sp.zeros(2)
    a = sp.Matrix([[0, 1], [-1, 0]])
    gamma = eye+6*a
    rot = (eye+3*a)*(eye-3*a).inv()
    assert rot.T*rot == eye and rot.det() == 1
    assert all(k % 36 == 0 for k in gamma.T*gamma-eye)
    assert all(k % 3 == 0 for k in gamma-eye) and any(k % 9 for k in gamma-eye)

    def glue(g):
        return (eye/18).row_join(zero).col_join((g/18).row_join(eye))

    x, y = glue(eye), glue(gamma)
    z = 18*sp.diag(1, 1, -1, -1)
    b, c = x.T*z*x, y.T*z*y
    assert b.det() == c.det() == 1
    for form in (b, c):
        assert all(t.is_Integer for t in form)
        assert all(t % 2 == 0 for t in form.diagonal())
    f = combine([8, 81], [y.inv()*x, y.inv()*sp.diag(eye, rot)*x])
    n = 8*81
    marked(f, b, c, n)
    assert f.det() % n == 1
    pure = eye.col_join(zero)
    assert all(t % n == 0 for t in f*x.inv()*pure - y.inv()*pure)

    # The missing vector v=(1,1,1) has length squared divisible by 3.
    # A local reflection may have a denominator at the chosen prime.
    v = sp.ones(3, 1)
    r = sp.eye(3) - 2*v*v.T/3
    assert r.det() == -1 and r.T*r == sp.eye(3) and r[0, 0].q == 3
    gamma = sp.eye(3) + 6*sp.ones(3)
    assert all(t % 3 == 0 for t in gamma-sp.eye(3))
    assert all(int(t.p) % 10 == 0 for t in r*gamma-sp.eye(3))
    reflect = sp.diag(sp.eye(3), r)

    def lattice(g):
        return (sp.eye(3)/30).row_join(sp.zeros(3)).col_join((g/30).row_join(sp.eye(3)))

    x = lattice(sp.eye(3))
    y = reflect*lattice(gamma)
    signed = 30*sp.diag(sp.eye(3), -sp.eye(3))
    b, c = x.T*signed*x, y.T*signed*y
    for form in (b, c):
        assert all(t.is_Integer for t in form)
        assert all(t % 2 == 0 for t in form.diagonal()) and form.det() == -1
    finite = [8, 81, 25]
    f = combine(finite, [y.inv()*x, y.inv()*reflect*x, y.inv()*x])
    n = 8*81*25
    marked(f, b, c, n)
    probes = sp.diag(sp.eye(3), sp.Matrix([[1, 0], [-1, 1], [0, -1]]))
    assert reflect*probes == probes
    assert all(t.is_Integer for t in y.inv()*probes)
    assert all(t % n == 0 for t in f*x.inv()*probes - y.inv()*probes)
    assert f.det() % 81 == 1 and f.det() % 25 == 24

    # Five probes for d=2 with G_22 irrational. Coordinates omit a common sqrt(2).
    a = sp.diag(1, 1+sp.sqrt(2))
    ref = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [2, 5, 2, -1],
                     [2, 5, -2, 1], [0, 0, -2, -1]]).T
    left = (a.inv().row_join(a)*ref).applyfunc(sp.simplify)
    right = (a.inv().row_join(-a)*ref).applyfunc(sp.simplify)
    mixed = columns((left[:, i]*right[:, i].T).reshape(4, 1) for i in range(5))
    weight = mixed.nullspace()[0].applyfunc(sp.simplify)
    assert all(v > 0 for v in weight) and ref.rank() == mixed.rank() == 4
    assert (left*sp.diag(*weight)*right.T).applyfunc(sp.simplify) == zero
    print("rational normals, mixed signs, hidden gluing and irrational balance OK")


def check_criterion():
    """Cayley variation, local correction at two and three, and binary gluings."""
    # A B-skew direction decreases every moved charge on a mixed hyperplane.
    I = sp.eye(2)
    S = sp.diag(I, -I)
    p, q = sp.Matrix([1, -2]), sp.Matrix([0, 2])
    k = sp.zeros(2).row_join(-p*q.T).col_join((-q*p.T).row_join(sp.zeros(2)))
    assert k.T*S == -S*k and k == k.T
    e = (sp.eye(4)+k/100)*(sp.eye(4)-k/100).inv()
    assert e.T*S*e == S and e.T*e != sp.eye(4)
    h = e.T*e
    candidate = S*h
    comm = S*candidate-candidate*S
    assert candidate**2 == sp.eye(4) and comm.T*S == -S*comm
    for x in (sp.Matrix([2, 1, 0, 0]), sp.Matrix([0, 0, 1, 0]),
              sp.Matrix([2, 0, 1, 1]), sp.Matrix([0, 2, 1, -2])):
        assert p.dot(x[:2, :]) == q.dot(x[2:, :])
        assert qform(h, x) <= x.dot(x)
        assert k*x == sp.zeros(4, 1) or qform(h, x) < x.dot(x)
        assert comm*x == sp.zeros(4, 1) or qform(comm, x) < 0

    # The chosen Gram matrix has absolute determinant 36. Use e=6 at
    # each bad prime. Work with rational representatives integral locally.
    b = sp.zeros(2).row_join(I).col_join(I.row_join(sp.zeros(2)))
    x = sp.diag(1, 3).col_join(sp.diag(1, 3))
    gram = x.T*b*x
    assert gram.det() == 36
    for p in (2, 3):
        a = sp.Matrix([[0, 3, 1, 4], [-3, 0, 2, 1], [-1, -2, 0, 1], [-4, -1, -1, 0]])
        t = p**6 * b*a
        y = (sp.eye(4)+t)*(sp.eye(4)-t).inv()*x
        assert y.T*b*y == gram
        assert all(int(s.p) % p**6 == 0 and int(s.q) % p for s in y-x)
        v, d = (x+y)/2, (y-x)/2
        pi = (v.T*b*v).inv()*v.T*b
        k = d*pi - b*pi.T*d.T*b - b*pi.T*(v.T*b*d)*pi
        assert k.T*b == -b*k and k*v == d
        assert all(int(s.p) % p == 0 and int(s.q) % p for s in k)
        g = (sp.eye(4)+k)*(sp.eye(4)-k).inv()
        assert g*x == y and g.T*b*g == b and g.det() == 1
        assert all(int(s.q) % p for s in g)

    # Every binary subspace of dimension at least six in 6..8 coordinates
    # contains a vector of weight six. Enumerate all parity-check matrices.
    for d in (6, 7, 8):
        for cols in product(range(2**(d-6)), repeat=d):
            total = 0
            for val in cols:
                total ^= val
            if d == 8:
                assert any(a ^ b == total for a, b in combinations(cols, 2))
            elif d == 7:
                assert total in cols
            else:
                assert total == 0
    v = sp.ones(6, 1)
    r = sp.eye(6)-v*v.T/3
    g = sp.ones(6)-sp.eye(6)
    assert r.T*r == sp.eye(6) and r.det() == -1
    assert all(s.p % 2 == 0 for s in r-g)
    assert sum(g[:, 0]) == 5
    for x in product(range(2), repeat=6):
        assert (sum(residue(g*sp.Matrix(x), 2))-sum(x)) % 4 == 0
    print("real descent, integral correction and the six-circle obstruction OK")


if __name__ == "__main__":
    for level in (3, 4):
        check_inverse(level)
        check_transfer(level)
        check_open(level)
        check_responses(level)
        check_modular(level)
        check_junctions(level)
    check_common_sectors()
    check_chiral()
    check_probes()
    check_criterion()
    check_assumptions()
    check_counterexample()
    check_stability()
    check_minimal_models()
    check_vertices()
