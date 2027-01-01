#!/usr/bin/env python3
"""Exact controls for the circle defect notes. Requires Python 3.11 and SymPy 1.14.

These finite checks test the formulas, including wrong orientations, false
absorption and the contribution of degenerate Virasoro primaries. They do
not certify the continuum sewing assumptions.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import ceil, gcd, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path

import sympy as sp


# Use exactly the finite-field rank tests in the companion MPO experiment.
shifts = run_path(str(Path(__file__).with_name("check-finite-shift-spectra.py")))


def recognition():
    g = sp.Matrix([[2, -1], [-1, 2]])
    m = sp.Matrix([[0, -1], [1, -1]])

    def fixed(v, p):
        return sum(not any(j % p for j in (v-sp.eye(v.rows))*sp.Matrix(x))
                   for x in product(range(p), repeat=v.rows))

    assert m**3 == sp.eye(2) and m.T*g*m == g and g.det() == 3
    assert 3 * fixed(m, 3) == 9
    v = sp.diag(m, m.inv().T)
    h = sp.diag(g, g.inv())
    b = sp.zeros(4)
    b[:2, 2:] = b[2:, :2] = sp.eye(2)
    assert v.T*h*v == h and v.T*b*v == b and abs(b.det()) == 1
    assert 3 * fixed(v, 3) == 27 < 81
    assert 2 * fixed(-sp.eye(4), 2) == 32 > 16
    print("odd-prime strict count, singular pairing and inversion controls OK")


def signed_clocks(n):
    """All signs, all pairs and triples, and the full pentagon at this order."""
    group = list(product(range(n), range(n), (1, -1)))
    prime, phases = shifts["field"](n)

    @cache
    def mul(g, h):
        a, b, e = g
        return (a+e*h[0]) % n, (b+e*h[1]) % n, e*h[2]

    @cache
    def carry(g, h):
        return (g[0]+g[2]*h[0]-mul(g, h)[0]) // n

    @cache
    def u(g, h):
        return g[2]*h[2]*carry(g, h)

    @cache
    def right(g, h, k):
        return g[2]*g[1]*carry(h, k)

    @cache
    def left(g, h, k):
        return -u(g, h)*k[1]

    def lam(g, h):
        return carry(g, h)*mul(g, h)[1]

    def rotate(g, c):
        return (g[2]*c-g[1]) % n

    @cache
    def site(g, c, link, v):
        q = (v-c) % n + n*link
        z = g[2]*q % (n*n)
        return rotate(g, c), z // n, g[0]*z % (n*n)

    for g in group:
        dim = 1 if g[2] == 1 and not g[0] else n
        rows = []
        for c, h, out in product(range(n), repeat=3):
            row = [0]*dim
            for v in range(n):
                w, end, a = site(g, c, h, v)
                assert w == rotate(g, c)
                if end == out:
                    if dim == 1 and v:
                        assert row[0] == phases[a]
                    row[v % dim] = phases[a]
            rows.append((c % dim, row))
        # Multiply the actual sparse matrices. Each has one possible row.
        products = []
        for (c, row), (v, other) in product(rows, repeat=2):
            if row[v] and any(other):
                a = [0]*(dim*dim)
                a[c*dim:(c+1)*dim] = [(row[v]*x) % prime for x in other]
                products.append(a)
        assert len(list(shifts["independent"](products, prime))) == dim**2

    for g, h in product(group, repeat=2):
        gh = mul(g, h)
        for c, link, v in product(range(n), repeat=3):
            w, j, x = site(h, c, link, v)
            t, l, y = site(g, w, j, rotate(h, v))
            a, b, z = site(gh, c, link, v)
            assert (t, l) == (a, b)
            assert (x+y-z-n*u(g, h)*(v-c)) % (n*n) == 0

    triples = list(product(group, repeat=3))
    for g, h, k in triples:
        gh, hk = mul(g, h), mul(h, k)
        assert mul(gh, k) == mul(g, hk)
        assert carry(g, h)+carry(gh, k) == g[2]*carry(h, k)+carry(g, hk)
        delta = lam(h, k)-lam(gh, k)+lam(g, hk)-lam(g, h)
        assert (left(g, h, k)+right(g, h, k)+delta) % n == 0
        for c in range(n):
            ltree = u(g, h)*rotate(k, c)+u(gh, k)*c
            rtree = (u(h, k)+u(g, hk))*c
            assert (ltree-rtree-left(g, h, k)) % n == 0

    for g, h, k, l in product(group, repeat=4):
        assert (right(h, k, l)-right(mul(g, h), k, l)+right(g, mul(h, k), l)
                -right(g, h, mul(k, l))+right(g, h, k)) % n == 0

    identity = 0, 0, 1
    for g in group:
        if g[2] < 0:
            assert mul(g, g) == identity
            assert right(g, identity, g)+right(g, g, g) == 0
        else:
            for endpoint, sign in ((left, -1), (right, 1)):
                powers = [(g[0]*j % n, g[1]*j % n, 1) for j in range(n)]
                assert (sum(endpoint(g, a, g) for a in powers) - sign*g[0]*g[1]) % n == 0
    if n > 2:
        # The two endpoint classes are distinct for the diagonal generator.
        assert (1-(-1)) % n
    if n == 2:
        # A genuine normalized mixed 3-cocycle of the elementary abelian group.
        # Trivial on the shifts AND the plain reflection. Missing another
        # reflection can change the class.
        def extra(g, h, k):
            return int(g[2] < 0)*h[0]*k[1]
        for g, h, k, l in product(group, repeat=4):
            assert (extra(h, k, l)-extra(mul(g, h), k, l)+extra(g, mul(h, k), l)
                    -extra(g, h, mul(k, l))+extra(g, h, k)) % 2 == 0
        assert all(not extra(g, h, k) for g, h, k in triples if g[2] == 1)
        assert {g for g in group if extra(g, g, g)} == {(1, 1, -1)}
    print("signed normal tensors, reduction, endpoint classes and pentagon OK", n)


def cost(s):
    """Reduced numerator times denominator."""
    return s.numerator*s.denominator


def phase_bits():
    # In the joint eigenbasis, P(1-U)(1-V) vanishes exactly when
    # every retained pair has at least one trivial phase.
    def trial(a, b, order):
        return all(m % order == 0 or w % order == 0
                   for m in range(0, a*b, a) for w in range(0, a*b, b))

    for n in list(range(2, 121)) + [144, 180, 210, 900]:
        factors = sorted(sp.factorint(n))
        p = factors[0]
        results = {}
        for a in sp.divisors(n):
            b = n//a
            if gcd(a, b) != 1:
                continue
            possible = [(a, b)]
            if isqrt(n)**2 == n:
                possible.append((isqrt(a), isqrt(b)))
            for r, s in possible:
                assert gcd(n, r**2) == a and gcd(n, s**2) == b
                bits = tuple(trial(r, s, p*q) for q in factors[1:])
                assert bits == tuple(a % (p*q) == 0 or b % (p*q) == 0 for q in factors[1:])
                assert results.setdefault(bits, sorted((a, b))) == sorted((a, b))
        assert len(results) == 2**(len(factors)-1)
    assert trial(6, 1, 6) and not trial(3, 2, 6)
    # Without the vacuum test, cancellation may pass the matrix test
    # with neither individual equality.
    u, v = sp.diag(1, -1), sp.diag(-1, 1)
    e = sp.eye(2)
    assert u != e and v != e and e + u*v == u + v
    print("unordered prime tests and false absorption control OK")


def marked_sectors(n):
    # Labels on the full n by n vector. The entries count lattice terms
    # in the primary sums, before the common oscillator factor.
    bounds = 3*n
    vector = {(u, v): Counter() for u, v in product(range(n), repeat=2)}
    for i, j in product(range(-bounds, bounds+1), repeat=2):
        vector[i % n, j % n][(i+j)**2, (i-j)**2] += 1

    def pair(a):
        b = n//a
        result = Counter()
        for (u, v), column in vector.items():
            if u % b == 0 and v % a == 0:
                result.update(column)
        explicit = Counter(((b*m+a*w)**2, (b*m-a*w)**2)
                           for m in range(-3*a, 3*a+1) for w in range(-3*b, 3*b+1))
        assert result == explicit
        assert min(i+j for i, j in result if i+j) == 2*min(a, b)**2
        return result

    for a, c in product(sp.divisors(n), repeat=2):
        assert (pair(a) == pair(c)) == (a == c or a*c == n)
    print("one common sector vector and distinct gapped-boundary sums OK", n)


def thermal_checks():
    # Exact finite instances of the integrated positive-probe identity.
    # A positive discrete measure with total mass 4 and a Gaussian-like
    # trigonometric kernel with nonnegative Fourier transform.
    i = sp.I
    mu = [1, 0, 2, 1]
    chars = [[i**(a*x) for a in range(4)] for x in range(4)]
    coeff = [sum(m*z for m, z in zip(mu, chi, strict=True)) for chi in chars]
    for k in range(1, 4):
        weight = [sp.Rational(v, 2*k+2) for v in (2*k, 1, 0, 1)]
        probe = [sum(weight[x]*sp.conjugate(coeff[x])*chars[x][a] for x in range(4))
                 for a in range(4)]
        assert all(z.expand() >= 0 for z in probe)
        assert (sum(mu[a]*probe[a] for a in range(4))
                - sum(w*z*sp.conjugate(z) for w, z in zip(weight, coeff, strict=True))).expand() == 0
    # The quadratic chirp is a counterexample to a uniform lower bound
    # without the positive-moment condition. At every discrete shift its
    # normalized Fourier sum has squared modulus 1/p, its mean square is 1.
    for p in (3, 5, 7, 11, 13):
        for a in range(p):
            diff = Counter((x*x+a*x-y*y-a*y) % p for x, y in product(range(p), repeat=2))
            assert diff[0] == 2*p-1 and all(diff[t] == p-1 for t in range(1, p))
        # A mass-one measure with first moment a unit phase would be
        # a point mass, making its second exponent 2 rather than 4.
        assert 2 % p != 4 % p
    # R = 1+sqrt(2) has 1/R = sqrt(2)-1. The irrational coefficient
    # of a chiral momentum is m +/- w. Keep the two entire bad diagonals.
    for l in range(1, 16):
        bad = sum(m == w or m == -w for m, w in product(range(-l, l+1), repeat=2))
        assert bad == 4*l+1 and Q(bad, (2*l+1)**2) <= Q(2, 2*l+1)
    print("positive-probe averaging, chirp control and exceptional rows OK")


def sqrt_q(q):
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return Q(a, b) if a*a == q.numerator and b*b == q.denominator else None


def index_maps(r2, s2):
    result = []
    for sign, q in ((1, s2/r2), (-1, s2*r2)):
        u = sqrt_q(q)
        if u is not None:
            p, r = u.numerator, u.denominator
            result.append((sign, u, (r, p) if sign == 1 else (p, r)))
    return result


def lattices(index):
    # Basis (m,0), (c,w), with m*w=index and 0<=c<m.
    return ((m, c, index//m) for m in sp.divisors(index) for c in range(m))


def common_sizes():
    qset = [Q(6), Q(3, 2), Q(24), Q(10), Q(1), Q(4, 9), Q(36), Q(3), Q(8, 3)]
    for r, s in product(qset, repeat=2):
        maps = index_maps(r, s)
        if not maps:
            continue
        assert len(maps) == 2 and prod(cost(q) for _, q, _ in maps) == lcm(cost(r), cost(s))
        for sign, q, (a, b) in maps:
            assert a*b == cost(q)
            for m, w in product(range(-3, 4), repeat=2):
                first, second = (q*m, w/q) if sign == 1 else (q*w, m/q)
                assert first*second == m*w
                assert first**2/s+s*second**2 == Q(m*m)/r+r*w*w
                assert (first.denominator == second.denominator == 1) == (m % a == w % b == 0)
        for index in range(1, 18):
            fit = any(m % a == c % a == w % b == 0 for m, c, w in lattices(index)
                      for _, _, (a, b) in maps)
            assert fit == any(index % cost(u) == 0 for _, u, _ in maps)
    assert sorted(cost(q) for _, q, _ in index_maps(Q(6), Q(3, 2))) == [2, 3]

    # Construct one witness testing all rectangles of the specified modulus.
    for index in range(1, 33):
        for m, c, w in lattices(index):
            a = gcd(m, c)
            # x has first coordinate a, y=(c,w) has minimal positive second.
            e = 0 if c == 0 else pow(c//a, -1, m//a)
            for modulus in (6, 12, 30):
                u = prod(p for p in sp.factorint(modulus) if e % p)
                h = e+u*(1-e*(c//a))
                assert gcd(modulus, h) == 1 and (a-h*c) % m == 0
                for i, j in product(sp.divisors(modulus), repeat=2):
                    assert (a % i == 0 and w*h % j == 0) == (m % i == c % i == w % j == 0)
    print("common sizes, arbitrary rank-two charge lattices and witnesses OK")


def projected_gap(n, lattice, reflection):
    """n is a nonsquare product. Work in quarters of a scaling dimension."""
    def labels(i):
        return [(0, n*i*i)] if i else [(j, 4*j*j) for j in range(4)]

    lowest = [(10**6, None), (10**6, None)]
    for j, k in product(range(-4, 5), repeat=2):
        if not lattice(j, k):
            continue
        assert lattice(k, j) and lattice(-j, -k)
        for (s, left), (t, right) in product(labels(j+k), labels(j-k)):
            dim = left+right
            if not dim:
                continue
            # Average the normalized operator on the orbit. A vector survives
            # iff each stabilizer element acts with phase +1. Include s,t also
            # when the state is above a charged ground primary.
            invisible = (j == k and (n*j*k+t) % 2 != 0)
            if reflection:
                invisible |= (j == k == 0 and (s+t) % 2 != 0)
                invisible |= (j == -k and (n*j*k+s) % 2 != 0)
            if invisible:
                continue
            for index in range(1+(left == right)):
                if dim < lowest[index][0]:
                    lowest[index] = dim, (j, k, s, t)
    return tuple((Q(x, 4), v) for x, v in lowest)


def charged_gaps():
    def index_e(n):
        return 4 if n == 2 else (2 if n < 8 else 1)

    for n in range(2, 51):
        if isqrt(n)**2 == n:
            continue
        e = index_e(n)
        h = next(i for i in range(1, 5) if n*i*i >= 16)
        case = (lambda j, k: j % 2 == k % 2 == 0) if n == 2 else (lambda j, k: (j+k) % e == 0)
        assert projected_gap(n, case, True)[0][0] == 4
        assert projected_gap(n, lambda j, k: (j+k) % h == 0, False)[1][0] == 8
        for index in range(1, max(e, h)):
            for m, c, w in lattices(index):
                def keep(j, k):
                    return k % w == 0 and (j-c*(k//w)) % m == 0
                if not (keep(0, m) and keep(w, c)):
                    continue
                if index < h:
                    assert keep(m, 0) and n*m*m < 16
                if index < e:
                    if index == 1:
                        assert n < 8 and keep(1, 0)
                    else:
                        assert n == 2 and (keep(1, 1) or keep(1, -1))
                        for phase in (1, -1):
                            surviving = next(j for j in range(2) if phase*(-1)**j == 1)
                            assert n+surviving**2 < 4
    assert 4*2*index_e(2) == 32 and 2*2*3 == 12
    print("charged all-spin and scalar optima including the dimension-three control OK")


def irrational_gaps():
    # R^2 = r*sqrt(2). Compare squared quantities over the rationals.
    for r in (Q(3, 4), Q(1), Q(3, 2), Q(2), Q(3), Q(4), Q(7), Q(10)):
        def excluded(j, k):
            x = j*j/(2*r) + k*k*r
            return 2*x*x < 16
        h = next(j for j in range(1, 12) if not excluded(j, 0))
        def enough(m, c, w, scalar):
            return not any((j or k) and (not scalar or not j*k)
                           and k % w == 0 and (j-c*(k//w)) % m == 0 and excluded(j, k)
                           for j, k in product(range(-h, h+1), range(-2, 3)))
        for scalar in (False, True):
            least = next(d for d in range(1, h+5)
                         if any(enough(*l, scalar) for l in lattices(d)))
            assert least == (h if scalar else max(4, h))
    print("irrational gap costs on all small sublattices OK")


def cyclic_traces(p, q):
    # K=C[q] x C[p]. The two lifts have phases in turns of an SU(2)
    # Cartan, with the Weyl sign identified by taking the smaller residue.
    n = p*q
    def reduced(j):
        return min(j % (2*n), -j % (2*n))
    return [(reduced(p*a+q*b), reduced(p*a-q*b)) for a, b in product(range(q), range(p))]


def joint_counts(p, q, stop):
    # Compute invariants directly from the weights of the SU(2) irreps.
    # An exponent pair (r,s) has momentum (r+s)/2 and winding (r-s)/2.
    def mult(j, k):
        return sum((r+s) % (2*q) == 0 and (r-s) % (2*p) == 0
                   for r, s in product(range(-j, j+1, 2), range(-k, k+1, 2)))
    return {(j, k): mult(j, k) for j in range(stop+1)
            for k in range(j % 2, stop-j+1, 2)}


def rotations():
    for n in range(1, 13):
        cases = []
        for p in sp.divisors(n):
            q = n//p
            if gcd(p, q) != 1:
                continue
            traces = cyclic_traces(p, q)
            data = Counter(min((x, y), (n-x, n-y)) for x, y in traces)
            cases.append((p, q, data, joint_counts(p, q, 2*n)))
        for (p, q, a, b), (p1, q1, c, d) in product(cases, repeat=2):
            assert (b == d) == (a == c) == ({p, q} == {p1, q1})
    # Independent sign choices lose the correlation between SU(2) lifts.
    x, y = joint_counts(6, 1, 12), joint_counts(3, 2, 12)
    assert all(x[j, k] == y[j, k] for j, k in x if j % 2 == 0)
    assert any(x[j, k] != y[j, k] for j, k in x if j % 2)
    print("joint rotation characters through twice the group order and sign control OK")


@cache
def primitive(j, r):
    # Sum of the spin-j characters over generators of the cyclic group C_r.
    return r*(2*(j//r)+1)-sum(primitive(j, d) for d in sp.divisors(r) if d != r)


def polyhedra():
    # Generate the actual permutation groups and split into element orders.
    from sympy.combinatorics.named_groups import AlternatingGroup, SymmetricGroup

    def spectrum(group):
        orders = Counter(int(g.order()) for g in group.generate_schreier_sims())
        values = [sum(Q(primitive(j, r)*count, int(sp.totient(r)))
                      for r, count in orders.items()) / sum(orders.values()) for j in range(7)]
        return orders, values

    a4, t = spectrum(AlternatingGroup(4))
    s4, o = spectrum(SymmetricGroup(4))
    a5, i = spectrum(AlternatingGroup(5))
    assert a4 == {1: 1, 2: 3, 3: 8} and t[:5] == [1, 0, 0, 1, 1]
    assert s4 == {1: 1, 2: 9, 3: 8, 4: 6} and o == [1, 0, 0, 0, 1, 0, 1]
    assert a5 == {1: 1, 2: 15, 3: 20, 5: 24} and i == [1, 0, 0, 0, 0, 0, 1]
    assert sum(count*Q(primitive(2, r), int(sp.totient(r)))**2
               for r, count in a5.items()) == 60

    def gaps(a, b, signs=None):
        sizes = []
        scalar = []
        for j, k in product(range(7), repeat=2):
            if j+k and (a[j]*b[k] or (signs and signs[0][j]*signs[1][k])):
                sizes.append(j*j+k*k)
                if j == k:
                    scalar.append(j*j+k*k)
        return min(sizes), min(scalar)

    def cyclic(m):
        return [2*(j//m)+1 for j in range(7)]
    assert gaps(i, i) == (36, 72) and 2*60**2 == 7200
    assert gaps(o, o) == (16, 32)
    sign = [x-y for x, y in zip(t, o, strict=True)]
    assert gaps(o, o, (sign, sign)) == (16, 18) and 2*24**2//2 == 576
    sign4 = [x-y for x, y in zip(cyclic(2), cyclic(4), strict=True)]
    assert gaps(o, cyclic(4), (sign, sign4)) == (1, 18)
    assert gaps(o, cyclic(4)) == (1, 32) and 2*24*4 == 192
    for n in (1, 2, 3, 5):
        assert gaps(i, cyclic(n)) == (1, 72)
    print("polyhedral characters, fibre products and scalar/all-spin distinction OK")


if __name__ == "__main__":
    recognition()
    for level in (2, 3, 4):
        signed_clocks(level)
    phase_bits()
    for level in (6, 12):
        marked_sectors(level)
    thermal_checks()
    common_sizes()
    charged_gaps()
    irrational_gaps()
    rotations()
    polyhedra()
