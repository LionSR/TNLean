#!/usr/bin/env python3
"""Exact checks for field decoding of permutation and monomial MPUs.

See docs/audits/2026-12-24_mpu_field_decoding.tex. Every rank and every
field operation below is exact; only the Python standard library is used.

1. Permutation MPUs. The coefficient tensor f(a, b) = [F(b) = a] is
   factored as a tensor train over GF(2). The script checks that its ranks
   are at most the rational cut ranks, compiles the in-place circuit of
   Theorem 1 into NOT, CNOT and Toffoli gates, runs it on every basis input,
   and compares its gate and auxiliary counts with the stated bounds.
2. Monomial MPUs with phases in the q-th roots of unity. The coefficients
   are reduced to F_p with p = 1 mod q. The script checks that the decoder
   of Theorem 2 recovers F(x) and the phase exponent on every basis input,
   and for q dividing 4 that the F_p ranks are at most the complex cut ranks.
"""

import itertools
import random
from fractions import Fraction


def letter(a, b):
    """Site letter of output bit a and input bit b."""
    return 2 * a + b


# --- exact ranks ---------------------------------------------------------


class Gauss:
    """Gaussian rationals, exact."""

    __slots__ = ("im", "re")

    def __init__(self, re, im=Fraction(0)):
        self.re, self.im = Fraction(re), Fraction(im)

    def __add__(self, o):
        return Gauss(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return Gauss(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return Gauss(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def inv(self):
        n = self.re * self.re + self.im * self.im
        return Gauss(self.re / n, -self.im / n)

    def __bool__(self):
        return bool(self.re) or bool(self.im)


def exact_rank(rows):
    """Rank of a matrix over Q(i), given as a list of rows of Gauss."""
    rows = [list(r) for r in rows]
    rank, ncols = 0, len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = rows[rank][c].inv()
        rows[rank] = [v * inv for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                f = rows[i][c]
                rows[i] = [v - f * w for v, w in zip(rows[i], rows[rank], strict=True)]
        rank += 1
    return rank


def cut_ranks(coeff, n):
    """Exact ranks of the consecutive unfoldings of a dict-valued tensor."""
    zero = Gauss(0)
    ranks = []
    for k in range(1, n):
        rows = {}
        for left in itertools.product(range(4), repeat=k):
            rows[left] = [coeff.get(left + right, zero)
                          for right in itertools.product(range(4), repeat=n - k)]
        ranks.append(exact_rank(list(rows.values())))
    return ranks


# --- tensor trains over F_p ----------------------------------------------


def factor_mod(mat, p):
    """Write mat = C R over F_p with R in reduced row echelon form."""
    b = [[v % p for v in row] for row in mat]
    pivots, rank = [], 0
    for c in range(len(b[0])):
        piv = next((i for i in range(rank, len(b)) if b[i][c]), None)
        if piv is None:
            continue
        b[rank], b[piv] = b[piv], b[rank]
        inv = pow(b[rank][c], p - 2, p)
        b[rank] = [v * inv % p for v in b[rank]]
        for i in range(len(b)):
            if i != rank and b[i][c]:
                f = b[i][c]
                b[i] = [(v - f * w) % p for v, w in zip(b[i], b[rank], strict=True)]
        pivots.append(c)
        rank += 1
    r = b[:rank]
    cmat = [[row[c] % p for c in pivots] for row in mat]
    for i, row in enumerate(mat):
        for j in range(len(row)):
            assert sum(cmat[i][t] * r[t][j] for t in range(rank)) % p == row[j] % p
    return cmat, r


def tensor_train(values, n, p):
    """Cores G[j][s] (r_j by r_{j+1}) of a tensor given on (letters)^n."""
    cur = [[values.get(w, 0) for w in itertools.product(range(4), repeat=n)]]
    cores = []
    for j in range(n - 1):
        r0 = len(cur)
        rest = 4 ** (n - j - 1)
        mat = [cur[a][s * rest:(s + 1) * rest] for a in range(r0) for s in range(4)]
        cmat, cur = factor_mod(mat, p)
        r1 = len(cur)
        cores.append([[[cmat[a * 4 + s][t] for t in range(r1)] for a in range(r0)]
                      for s in range(4)])
    cores.append([[[cur[a][s]] for a in range(len(cur))] for s in range(4)])
    return cores


def matvec(m, v, p):
    return [sum(m[i][k] * v[k] for k in range(len(v))) % p for i in range(len(m))]


def vecmat(v, m, p):
    return [sum(v[i] * m[i][k] for i in range(len(v))) % p for k in range(len(m[0]))]


def decode(cores, x, p):
    """Greedy prefix decoding of Theorem 1 and Theorem 2."""
    n = len(cores)
    rho = [None] * (n + 1)
    rho[n] = [1]
    for j in range(n, 0, -1):
        g = cores[j - 1]
        h = [[(g[letter(0, x[j - 1])][i][k] + g[letter(1, x[j - 1])][i][k]) % p
              for k in range(len(rho[j]))] for i in range(len(g[0]))]
        rho[j - 1] = matvec(h, rho[j], p)
    lam, out = [1], []
    for j in range(1, n + 1):
        g = cores[j - 1]
        marg = [sum(u * w for u, w in zip(lam, matvec(g[letter(c, x[j - 1])], rho[j], p),
                                          strict=True)) % p for c in (0, 1)]
        assert sorted(bool(m) for m in marg) == [False, True]
        a = 0 if marg[0] else 1
        out.append(a)
        lam = vecmat(lam, g[letter(a, x[j - 1])], p)
    return tuple(out), lam[0]


# --- compiled reversible circuit for permutations -------------------------


class Circuit:
    def __init__(self):
        self.nbits, self.gates = 0, []

    def alloc(self, k):
        start = self.nbits
        self.nbits += k
        return list(range(start, start + k))

    def x(self, t):
        self.gates.append((t,))

    def cx(self, c, t):
        self.gates.append((c, t))

    def ccx(self, c1, c2, t):
        self.gates.append((c1, c2, t))

    def run(self, bits):
        for g in self.gates:
            if len(g) == 1:
                bits[g[0]] ^= 1
            elif len(g) == 2:
                bits[g[1]] ^= bits[g[0]]
            else:
                bits[g[2]] ^= bits[g[0]] & bits[g[1]]


def compute_block(circ, cores, xreg):
    """Gates computing rho, w, a, a x and lambda from x into fresh bits."""
    n = len(cores)
    start = len(circ.gates)
    rk = [1] + [len(cores[j][0][0]) for j in range(n)]  # rk[j] = r_j
    rho = [circ.alloc(rk[j]) for j in range(n + 1)]
    circ.x(rho[n][0])
    for j in range(n, 0, -1):
        g = cores[j - 1]
        for i in range(rk[j - 1]):
            for k in range(rk[j]):
                h0 = g[letter(0, 0)][i][k] ^ g[letter(1, 0)][i][k]
                h1 = g[letter(0, 1)][i][k] ^ g[letter(1, 1)][i][k]
                if h0:
                    circ.cx(rho[j][k], rho[j - 1][i])
                if h0 ^ h1:
                    circ.ccx(xreg[j - 1], rho[j][k], rho[j - 1][i])
    lam = [circ.alloc(rk[j]) for j in range(n + 1)]
    circ.x(lam[0][0])
    out = circ.alloc(n)
    for j in range(1, n + 1):
        g = cores[j - 1]
        xj, aj = xreg[j - 1], out[j - 1]
        w = circ.alloc(rk[j - 1])
        for i in range(rk[j - 1]):
            for k in range(rk[j]):
                m0, m1 = g[letter(1, 0)][i][k], g[letter(1, 1)][i][k]
                if m0:
                    circ.cx(rho[j][k], w[i])
                if m0 ^ m1:
                    circ.ccx(xj, rho[j][k], w[i])
        for i in range(rk[j - 1]):
            circ.ccx(lam[j - 1][i], w[i], aj)
        ax = circ.alloc(1)[0]
        circ.ccx(aj, xj, ax)
        for i in range(rk[j - 1]):
            for k in range(rk[j]):
                g00, g01 = g[letter(0, 0)][i][k], g[letter(0, 1)][i][k]
                g10, g11 = g[letter(1, 0)][i][k], g[letter(1, 1)][i][k]
                if g00:
                    circ.cx(lam[j - 1][i], lam[j][k])
                if g10 ^ g00:
                    circ.ccx(aj, lam[j - 1][i], lam[j][k])
                if g01 ^ g00:
                    circ.ccx(xj, lam[j - 1][i], lam[j][k])
                if g11 ^ g10 ^ g01 ^ g00:
                    circ.ccx(ax, lam[j - 1][i], lam[j][k])
    return start, out


def xor_permutation(circ, cores, xreg, yreg):
    """C_F: y <- y xor F(x), with all scratch bits returned to zero."""
    start, out = compute_block(circ, cores, xreg)
    block = circ.gates[start:]
    for a, y in zip(out, yreg, strict=True):
        circ.cx(a, y)
    circ.gates.extend(reversed(block))
    return len(block)


def in_place_circuit(perm, n):
    """The in-place circuit of Theorem 1, with its two data registers."""
    cores = tensor_train(coefficients(perm, n), n, 2)
    inv = {v: k for k, v in perm.items()}
    cores_inv = tensor_train(coefficients(inv, n), n, 2)
    circ = Circuit()
    xreg, yreg = circ.alloc(n), circ.alloc(n)
    base = circ.nbits
    xor_permutation(circ, cores, xreg, yreg)
    used = circ.nbits
    for a, b in zip(xreg, yreg, strict=True):
        circ.cx(a, b)
        circ.cx(b, a)
        circ.cx(a, b)
    # The scratch bits are zero again, so the inverse computation reuses them.
    circ.nbits = base
    xor_permutation(circ, cores_inv, xreg, yreg)
    circ.nbits = max(used, circ.nbits)
    return circ, xreg


def coefficients(perm, n, phase=None):
    """Nonzero entries of the coefficient tensor of x -> phase(x) |perm(x)>."""
    coeff = {}
    for x, y in perm.items():
        coeff[tuple(letter(y[j], x[j]) for j in range(n))] = 1 if phase is None else phase(x)
    return coeff


# --- examples ------------------------------------------------------------


def circuit_permutation(rng, n, length, phases=0):
    """A random reversible circuit, optionally with phase gates of order q."""
    gates = [(rng.choice(["x", "cx", "ccx", "swap"] + ["ph", "cph"] * (phases > 0)),
              rng.sample(range(n), 3), rng.randrange(max(phases, 1)))
             for _ in range(length)]
    perm, expo = {}, {}
    for x in itertools.product((0, 1), repeat=n):
        v, t = list(x), 0
        for kind, q, k in gates:
            if kind == "x":
                v[q[0]] ^= 1
            elif kind == "cx":
                v[q[1]] ^= v[q[0]]
            elif kind == "ccx":
                v[q[2]] ^= v[q[0]] & v[q[1]]
            elif kind == "swap":
                v[q[0]], v[q[1]] = v[q[1]], v[q[0]]
            elif kind == "ph":
                t += k * v[q[0]]
            else:
                t += k * v[q[0]] * v[q[1]]
        perm[x], expo[x] = tuple(v), t % max(phases, 1)
    return perm, expo


def arithmetic_permutation(n, fun):
    perm = {}
    for x in itertools.product((0, 1), repeat=n):
        v = sum(b << i for i, b in enumerate(x))
        w = fun(v, n) % 2 ** n
        perm[x] = tuple((w >> i) & 1 for i in range(n))
    return perm


def check_permutation(perm, n, stats):
    circ, xreg = in_place_circuit(perm, n)
    cores = tensor_train(coefficients(perm, n), n, 2)
    q_ranks = cut_ranks({k: Gauss(v) for k, v in coefficients(perm, n).items()}, n)
    tt_ranks = [len(c[0][0]) for c in cores[:-1]]
    assert all(r <= q for r, q in zip(tt_ranks, q_ranks, strict=True))
    stats["rank_gaps"] += sum(r < q for r, q in zip(tt_ranks, q_ranks, strict=True))
    d = max([1] + q_ranks)
    gates, aux = len(circ.gates), circ.nbits - n
    assert gates <= 32 * n * d * d + 4 * n * d + 9 * n + 8, (gates, n, d)
    assert aux <= 3 * (n + 1) * d + 3 * n, (aux, n, d)
    for x in perm:
        bits = [0] * circ.nbits
        for i, b in zip(xreg, x, strict=True):
            bits[i] = b
        circ.run(bits)
        assert tuple(bits[i] for i in xreg) == perm[x]
        assert not any(bits[i] for i in range(circ.nbits) if i not in xreg)
        stats["inputs"] += 1
    stats["circuits"] += 1


def check_monomial(perm, expo, n, q, p, stats):
    g = next(h for h in range(2, p)
             if pow(h, q, p) == 1 and all(pow(h, k, p) != 1 for k in range(1, q)))
    coeff = coefficients(perm, n, lambda x: pow(g, expo[x], p))
    inv = {v: k for k, v in perm.items()}
    coeff_inv = {tuple(letter(x[j], perm[x][j]) for j in range(n)): pow(g, expo[x], p)
                 for x in perm}
    cores = tensor_train(coeff, n, p)
    cores_inv = tensor_train(coeff_inv, n, p)
    if 4 % q == 0:
        unit = [Gauss(1), Gauss(0, 1), Gauss(-1), Gauss(0, -1)]
        exact = coefficients(perm, n, lambda x: unit[expo[x] * (4 // q)])
        q_ranks = cut_ranks(exact, n)
        assert all(len(c[0][0]) <= r for c, r in zip(cores, q_ranks, strict=False))
    for x in perm:
        y, val = decode(cores, x, p)
        assert y == perm[x] and val == pow(g, expo[x], p)
        assert decode(cores_inv, y, p)[0] == x == inv[y]
        stats["inputs"] += 1
    stats["circuits"] += 1


def main():
    rng = random.Random(20261224)
    perm_stats = {"inputs": 0, "circuits": 0, "rank_gaps": 0}
    for n in (3, 4, 5):
        for _ in range(40):
            check_permutation(circuit_permutation(rng, n, rng.randint(1, 3 * n))[0], n,
                              perm_stats)
    for _ in range(300):
        domain = list(itertools.product((0, 1), repeat=3))
        image = domain[:]
        rng.shuffle(image)
        check_permutation(dict(zip(domain, image, strict=True)), 3, perm_stats)
    # A four-bit permutation whose middle cut has GF(2) rank 10 and rational rank 11.
    images = [1, 13, 2, 3, 0, 9, 8, 12, 5, 15, 11, 14, 10, 4, 7, 6]
    domain = list(itertools.product((0, 1), repeat=4))
    check_permutation({x: tuple((w >> i) & 1 for i in range(4))
                       for x, w in zip(domain, images, strict=True)}, 4, perm_stats)
    assert perm_stats["rank_gaps"] >= 1
    for n in (5, 6):
        for fun in (lambda v, n: v + 11, lambda v, n: 5 * v, lambda v, n: v ^ (v >> 1),
                    lambda v, n: v ^ 1 if v >> 1 == 2 ** (n - 1) - 1 else v):
            check_permutation(arithmetic_permutation(n, fun), n, perm_stats)
    print("permutation MPUs: {circuits} compiled circuits, {inputs} basis inputs, "
          "{rank_gaps} cuts with GF(2) rank below the rational rank".format(**perm_stats))

    mono_stats = {"inputs": 0, "circuits": 0}
    for q, p in ((2, 3), (4, 5), (3, 7), (8, 17)):
        for n in (3, 4):
            for _ in range(15):
                perm, expo = circuit_permutation(rng, n, rng.randint(1, 3 * n), phases=q)
                check_monomial(perm, expo, n, q, p, mono_stats)
    print("monomial MPUs: {circuits} examples, {inputs} basis inputs decoded".format(
        **mono_stats))


if __name__ == "__main__":
    main()
