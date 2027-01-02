"""Finite checks for the research note in this directory.

Needs numpy. Runs in under a minute: OPENBLAS_NUM_THREADS=2 python3 -B checks.py
Every assertion compares two independent computations or tests a stated failure.
"""
import itertools
import math

import numpy as np

# ---------------------------------------------------------------- D(S3)
ELEMS = list(itertools.permutations(range(3)))
IX = {g: i for i, g in enumerate(ELEMS)}
MUL = np.array([[IX[tuple(a[b[i]] for i in range(3))] for b in ELEMS] for a in ELEMS])
E = IX[(0, 1, 2)]
INV = [int(np.where(MUL[g] == E)[0][0]) for g in range(6)]


def conj(x, g):
    return MUL[MUL[x, g], INV[x]]


def centralizer(g):
    return [h for h in range(6) if MUL[g, h] == MUL[h, g]]


def order(g):
    k, p = 1, g
    while p != E:
        p, k = MUL[p, g], k + 1
    return k


ROT = next(g for g in range(6) if order(g) == 3)
REF = next(g for g in range(6) if order(g) == 2)
W3 = np.exp(2j * np.pi / 3)
NAMES = ["1", "a1", "a2", "b", "b1", "b2", "c", "c1"]
DIM = np.array([1, 1, 2, 2, 2, 2, 3, 3])
SPIN = np.array([1, 1, 1, 1, W3, W3**2, 1, -1])
SECTORS = [
    (E, {g: 1 for g in range(6)}),
    (E, {g: -1 if order(g) == 2 else 1 for g in range(6)}),
    (E, {g: {1: 2, 2: 0, 3: -1}[order(g)] for g in range(6)}),
    *[(ROT, {E: 1, ROT: W3**k, INV[ROT]: W3 ** (2 * k)}) for k in range(3)],
    *[(REF, {E: 1, REF: (-1) ** k}) for k in range(2)],
]
PAIRS = [(g, h) for g in range(6) for h in centralizer(g)]


def s_matrix():
    s = np.zeros((8, 8), complex)
    for a, (g1, c1) in enumerate(SECTORS):
        for b, (g2, c2) in enumerate(SECTORS):
            for x in range(6):
                y = conj(x, g2)
                if MUL[g1, y] == MUL[y, g1]:
                    s[a, b] += np.conj(c1[y] * c2[conj(INV[x], g1)])
            s[a, b] /= len(centralizer(g1)) * len(centralizer(g2))
    assert abs(s.imag).max() < 1e-12
    return s.real


def sector_projection():
    """Rows: sectors. Columns: commuting pairs (twist, inserted symmetry)."""
    p = np.zeros((8, len(PAIRS)), complex)
    for a, (g0, ch) in enumerate(SECTORS):
        for b, (g, h) in enumerate(PAIRS):
            xs = [x for x in range(6) if conj(x, g0) == g]
            if xs:
                p[a, b] = np.conj(ch[conj(INV[xs[0]], h)]) / 6
    return p


S, PROJ = s_matrix(), sector_projection()
assert np.allclose(S @ S, np.eye(8))
assert np.allclose(np.linalg.matrix_power(S @ np.diag(SPIN), 3), np.eye(8))


def integer_vectors():
    """All S-invariant integer vectors with one trivial state."""
    out = {}
    for v in itertools.product(*[range(d + 1) for d in DIM[1:]]):
        n = np.array((1,) + v)
        if np.allclose(S @ n, n):
            out[" + ".join(f"{k}{a}" if k > 1 else a for a, k in zip(NAMES, n) if k)] = (
                bool(np.allclose(n * SPIN, n)))
    return out


VECTORS = integer_vectors()
LAGRANGIAN = ["1 + a1 + 2a2", "1 + a1 + 2b", "1 + a2 + c", "1 + b + c"]
assert len(VECTORS) == 8 and all(VECTORS[v] for v in LAGRANGIAN)
# invariant under S and T, equal weights of a2 and b, and yet no algebra
assert VECTORS["1 + a1 + a2 + b"] and "1 + a1 + a2 + b" not in LAGRANGIAN
print("S-invariant integer vectors, and whether T fixes them:", VECTORS)


# ---------------------------------------------------- Potts model on a torus
def potts(length, coupling):
    c = np.array(list(itertools.product(range(3), repeat=length)))
    weights = 3 ** np.arange(length)[::-1]
    w = np.ones((3, 3)) + (np.exp(coupling) - 1) * np.eye(3)
    hop = np.array([[1.0]])
    for _ in range(length):
        hop = np.kron(hop, w)
    data = {}
    for g in range(6):
        act = np.array(ELEMS[g])
        bonds = (c[:, :-1] == c[:, 1:]).sum(1) + (c[:, -1] == act[c[:, 0]])
        half = np.exp(coupling * bonds / 2)
        ev, u = np.linalg.eigh(half[:, None] * hop * half[None, :])
        for h in centralizer(g):
            image = np.array(ELEMS[h])[c] @ weights
            data[g, h] = ev, np.einsum("xi,xi->i", u[image], u)
    return data


def sector_sums(data, height, unit):
    z = [(np.exp(height * (np.log(np.abs(data[q][0])) - unit)) * data[q][1]).sum() for q in PAIRS]
    return (PROJ @ z).real


SELF_DUAL = np.log(1 + np.sqrt(3))
SIZES = (2, 3, 4, 5, 6)
RATIO = {}
for shift in (-0.25, 0.0, 0.25):
    dat = {n: potts(n, SELF_DUAL + shift) for n in SIZES}
    top = {n: np.log(dat[n][E, E][0].max()) for n in SIZES}
    for n in SIZES:
        for m in SIZES:
            a = sector_sums(dat[n], m, top[n])
            b = sector_sums(dat[m], n, top[n] * m / n)
            assert abs(a - S @ b).max() < 1e-12 * a[0]          # exact exchange of the two directions
            assert (a <= DIM * a[0] * (1 + 1e-12)).all()       # the trivial sector dominates
        z = sector_sums(dat[n], n, top[n])
        assert abs(DIM @ z - 6 * z[0]) < 1e-11
        if shift == 0:
            RATIO[n] = z[2] / (z[0] + z[1] + 2 * z[2])
            assert 1 / 6 <= RATIO[n] <= 1 / 4 and abs(z[2] - z[3]) < 1e-12


def character(h, c, terms=12):
    """Virasoro character of M(6,5) at modulus i, by Rocha-Caridi."""
    q = np.exp(-2 * np.pi)
    for r in range(1, 5):
        for s in range(1, 6):
            if abs(((6 * r - 5 * s) ** 2 - 1) / 120 - h) < 1e-12:
                num = sum(q ** ((60 * k + 6 * r - 5 * s) ** 2 / 120) - q ** ((60 * k + 6 * r + 5 * s) ** 2 / 120)
                          for k in range(-terms, terms + 1))
                eta = q ** (1 / 24) * np.prod([1 - q**n for n in range(1, 60)])
                return num / eta
    raise ValueError(h)


x = sum((character(a, 0.8) + character(b, 0.8)) ** 2 for a, b in ((0, 3), (2 / 5, 7 / 5)))
y = character(2 / 3, 0.8) ** 2 + character(1 / 15, 0.8) ** 2
LIMIT = y / (x + 2 * y)
print("R(L) = Z_a2/Z_ee on L x L at the self-dual point:", {n: round(float(r), 5) for n, r in RATIO.items()},
      " continuum", round(float(LIMIT), 5), " gapped value 0.25")
assert abs(RATIO[6] - LIMIT) < 0.005 and LIMIT < 0.24


# -------------------------------------- commuting tensors and the Yang-Baxter equation
ETA = 0.7


def lax(u):
    t = np.zeros((2, 2, 2, 2))
    for s in range(2):
        for k in range(2):
            t[s, s, k, k] = np.sin(u + ETA) if s == k else np.sin(u)
    t[0, 1, 1, 0] = t[1, 0, 0, 1] = np.sin(ETA)
    return t


def stack(a, b):
    n = a.shape[2] * b.shape[2]
    return np.einsum("ikab,kjcd->ijacbd", a, b).reshape(2, 2, n, n)


def span_dimension(t, steps=8):
    d = t.shape[2]
    mats, basis = t.reshape(-1, d, d), np.eye(d).reshape(1, -1)
    for _ in range(steps):
        v = np.einsum("kab,lbc->klac", basis.reshape(-1, d, d), mats).reshape(-1, d * d)
        _, sv, vh = np.linalg.svd(v, full_matrices=False)
        basis = vh[: int((sv > 1e-9 * sv[0]).sum())]
    return len(basis)


def gauges(a, b):
    d = a.shape[2]
    rows = [np.kron(np.eye(d), p.T) - np.kron(q, np.eye(d))
            for p, q in zip(a.reshape(-1, d, d), b.reshape(-1, d, d))]
    _, sv, vh = np.linalg.svd(np.concatenate(rows))
    return [v.reshape(d, d) for v, t in zip(vh, sv) if t < 1e-9]


u1, u2, u3 = 0.31, 1.17, 0.55
assert span_dimension(stack(lax(u1), lax(u2))) == 16
assert span_dimension(stack(stack(lax(u1), lax(u2)), lax(u3))) == 64
assert span_dimension(stack(lax(u1), lax(u1 + ETA))) == 13      # normality is lost at the fusion point


def r_matrix(u, v):
    found = gauges(stack(lax(u), lax(v)), stack(lax(v), lax(u)))
    assert len(found) == 1
    return found[0]


one = np.eye(2)
left = np.kron(r_matrix(u2, u3), one) @ np.kron(one, r_matrix(u1, u3)) @ np.kron(r_matrix(u1, u2), one)
right = np.kron(one, r_matrix(u1, u2)) @ np.kron(r_matrix(u1, u3), one) @ np.kron(one, r_matrix(u2, u3))
k = np.argmax(abs(right))
assert abs(left - left.flat[k] / right.flat[k] * right).max() < 1e-12


def ring(t, length):
    m, n = t, 2
    for _ in range(length - 1):
        m = np.einsum("ijab,klbc->ikjlac", m, t).reshape(2 * n, 2 * n, t.shape[2], -1)
        n *= 2
    return np.einsum("ijaa->ij", m)


pair = stack(lax(u1), lax(u1 + ETA))
q = np.array([[1, 0, 0, 0], [0, 0.5**0.5, 0.5**0.5, 0], [0, 0, 0, 1]])
spin_one = np.einsum("xa,ijab,yb->ijxy", q, pair, q)
scalar = np.sin(u1 + 2 * ETA) * np.sin(u1)
for n in range(1, 7):
    assert abs(ring(pair, n) - ring(spin_one, n) - scalar**n * np.eye(2**n)).max() < 1e-12
print("Commuting six-vertex tensors: one gauge, Yang-Baxter up to scale, and T(u)T(u+eta)=T_2(u)+s^L, s=%.4f" % scalar)

# ------------------------------------------ approximate relations: norm against trace norm
for n in range(1, 11):
    ones = np.array([sum(w) for w in itertools.product((0, 1), repeat=n)])
    error = 0.5**ones - 0.0**ones
    assert abs(error).max() == 0.5                               # the operator norm never decays
    assert np.isclose((error**2).mean(), (5 / 8) ** n - 0.5**n)  # the normalized trace norm does

# --------------------------------------------------- cost of an approximate duality
GRID = 2**18
K = 2 * np.pi * (np.arange(GRID) + 0.5) / GRID
for g in (1.5, 1.1, 1.01):
    a, b = g - np.exp(1j * K), 1 / g - np.exp(1j * K)
    rate = -np.log(abs(1 + a / abs(a) * np.conj(b / abs(b))) / 2).mean()
    assert abs(rate - np.log(2 * g / (1 + g))) < 1e-5            # tends to half the inverse correlation length

erf = np.vectorize(math.erf)
for width in (0.2, 0.1, 0.05):
    w = np.exp(1j * np.pi * (1 + erf((K - np.pi) / width)))
    rate = -np.log(abs(1 + w) / 2 + 1e-300).mean()
    tail = [abs(np.fft.fft(w))[int(t / width)] for t in (6, 12, 18)]
    assert abs(rate / width - 0.2112) < 1e-3                     # cheap: the cost is proportional to the width
    assert tail[1] ** 2 > tail[0] * tail[2]                      # the decay rate itself grows
print("Duality cost: log(2g/(1+g)) for the Ising chain; 0.2112*width for the error-function symbols")

# --------------------------------------------------------------- symmetric refinement
PAULI = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]


def positive(m):
    r = np.zeros((4, 4))
    r[0, 0], r[1:, 1:] = 1, m
    c = sum(r[a, b] * np.kron(PAULI[a], PAULI[b].T) for a in range(4) for b in range(4))
    return np.linalg.eigvalsh(c).min() > -1e-12


channel = np.diag([-0.25, -0.25, 0.25])
root = np.zeros((3, 3))
root[0, 1], root[1, 0], root[2, 2] = -0.5, 0.5, 0.5
flip = np.diag([1, -1, -1])
cube = np.diag([-(0.25 ** (1 / 3)), -(0.25 ** (1 / 3)), 0.25 ** (1 / 3)])
assert positive(channel) and positive(root) and np.allclose(root @ root, channel)
assert np.allclose(flip @ channel, channel @ flip) and not np.allclose(flip @ root, root @ flip)
assert positive(cube) and np.allclose(cube @ cube @ cube, channel) and np.allclose(cube @ flip, flip @ cube)
print("Refinement: a square root exists, none commutes with O(2), and a symmetric cube root exists")

# ------------------------- a radical that costs no energy, and one that does
def open_operators(tensor, length):
    """All products on an interval with free virtual ends."""
    m, n, d = tensor, 2, tensor.shape[2]
    for _ in range(length - 1):
        m = np.einsum("ijab,klbc->ikjlac", m, tensor).reshape(2 * n, 2 * n, d, d)
        n *= 2
    return m.transpose(2, 3, 0, 1).reshape(-1, n, n)


def local(op, site, length):
    out = np.eye(1)
    for j in range(length):
        out = np.kron(out, op if j == site else np.eye(2))
    return out


X, Z = PAULI[1].real, PAULI[3].real
cz = np.zeros((2, 2, 2, 2))                                     # Levin-Gu edge symmetry, arXiv:2509.03600, Sec. 2
cz[0, 1], cz[1, 0] = [[1, 1], [0, 0]], [[0, 0], [-1, 1]]
unit = np.zeros((2, 2, 3, 3))                                   # its square: indecomposable, closes to the identity
unit[0, 0], unit[1, 1] = [[0, -1, 1], [0, 1, -1], [0, 0, 0]], [[0, 1, 1], [0, 1, 1], [0, 0, 0]]
fermion = np.zeros((2, 2, 2, 2))                                # the open charge sum_j Z...Z c_j
fermion[0, 0], fermion[1, 1], fermion[0, 1] = np.eye(2), np.diag([-1, 1]), [[0, 1], [0, 0]]
n = 4
ring_square = np.einsum("aaij->ij", open_operators(unit, n).reshape(3, 3, 2**n, 2**n))
assert np.allclose(ring_square, np.eye(2**n))
marked = np.concatenate([open_operators(cz, n), open_operators(unit, n)])
ising = local(Z, 1, n) @ local(Z, 2, n)
levin_gu = local(X, 1, n) @ (np.eye(2**n) - local(Z, 0, n) @ local(Z, 2, n))
for h in (ising, levin_gu):                                     # both commute with every open insertion
    assert all(np.allclose(h @ o, o @ h) for o in marked)
assert not all(np.allclose(local(X, 1, n) @ o, o @ local(X, 1, n)) for o in marked)


def trace_norms(tensor):
    return [max((o**2).sum() / 2**m for o in open_operators(tensor, m)) for m in range(1, 8)]


bounded, growing = trace_norms(unit), trace_norms(fermion)
assert max(bounded) <= 1 + 1e-12 and np.allclose(growing, [max(1, m / 2) for m in range(1, 8)])
print("Open radicals: bounded", np.round(bounded, 3), " growing", np.round(growing, 3))

# the W algebra: the insertion grows in norm but is exponentially rare, and a gapped product state survives
wave = np.zeros((2, 2, 2, 2))
wave[0, 0], wave[1, 0] = np.eye(2), [[0, 1], [0, 0]]
pair_of_ones = (np.eye(2**n) - local(Z, 1, n)) @ (np.eye(2**n) - local(Z, 2, n)) / 4
assert all(np.allclose(pair_of_ones @ o, o @ pair_of_ones) for o in open_operators(wave, n))
for m in (4, 6, 8):
    grown = open_operators(wave, m)
    assert np.isclose(max(np.linalg.norm(o, 2) for o in grown), m**0.5)
    assert max((o**2).sum() for o in grown) / 2**m <= m / 2**m + 1e-12

# ------------ commensurate to incommensurate through a point with linear dispersion
def bands(k, t):
    """Two-band chain sin(k) sz + (t + 1 - cos k) sx + (t + t^2), finite range, couplings polynomial in t."""
    size = np.sqrt(np.sin(k) ** 2 + (t + 1 - np.cos(k)) ** 2)
    return t + t * t - size, t + t * t + size


k = np.linspace(-np.pi, np.pi, 400001)
for t in (0.02, 0.05, 0.1):
    below, above = bands(k, -t)
    assert below.max() < 0 < above.min() and np.isclose(above.min() - below.max(), 2 * t)   # a gap at momentum zero
    energies = bands(k, t)
    zeros = np.concatenate([k[:-1][e[:-1] * e[1:] < 0] for e in energies])
    assert len(zeros) == 2 and abs(zeros[1] / t**1.5 - 2**0.5) < 0.1 + t                     # a moving Fermi point
low, high = bands(np.array([1e-3, 2e-3]), 0.0)
assert np.allclose(high, [1e-3, 2e-3], rtol=1e-5) and np.allclose(low, -high)                # linear at the transition
print("A fine-tuned commensurate-incommensurate transition with z=1")

# ------------ two dual charges on a clock chain: which Hamiltonians commute with both
def clock_charges(N):
    """Terms of Q = sum q(X_j) and Q' = sum q(Z_j^* Z_{j+1}), as Weyl strings, with exp(2 pi i q(x)/N) = x."""
    w = np.exp(2j * np.pi / N)
    c = [0] + [-1 / (1 - w ** (-m)) for m in range(1, N)]
    x = w ** np.arange(N)
    assert np.allclose((N - 1) / 2 + sum(c[m] * x**m for m in range(1, N)), np.arange(N))
    return w, [(c[m], t, kind) for m in range(1, N) for kind, t in enumerate([((m, 0),), ((0, N - m), (0, m))])]


def commuting(N, r, translates):
    """Dimension of the operators of range r commuting with both charges: sums over translates, or strictly local ones."""
    w, terms = clock_charges(N)
    site = list(itertools.product(range(N), repeat=2))
    words = [s for s in itertools.product(site, repeat=r)] if not translates else [
        s for n in range(1, r + 1) for s in itertools.product(site, repeat=n) if s[0] != (0, 0) and s[-1] != (0, 0)]
    rows, entries = {}, {}
    for col, s in enumerate(words):
        big = ((0, 0),) + s + ((0, 0),)
        for coef, t, kind in terms:
            for p in range(len(big) - len(t) + 1):
                u = ((0, 0),) * p + t + ((0, 0),) * (len(big) - len(t) - p)
                e1, e2 = (sum(a[1] * b[0] for a, b in zip(*pair)) for pair in ((big, u), (u, big)))
                if (e1 - e2) % N:
                    out = [((a[0] + b[0]) % N, (a[1] + b[1]) % N) for a, b in zip(big, u)]
                    while translates and out and out[0] == (0, 0):
                        out.pop(0)
                    while translates and out and out[-1] == (0, 0):
                        out.pop()
                    row = rows.setdefault((kind, tuple(out)), len(rows))
                    entries[row, col] = entries.get((row, col), 0) + coef * (w**e1 - w**e2)
    M = np.zeros((len(rows), len(words)), complex)
    for (i, j), v in entries.items():
        M[i, j] = v
    return len(words) - np.linalg.matrix_rank(M, tol=1e-9)


for N, r in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
    assert commuting(N, r, True) == r - 1
for N, r in ((2, 3), (3, 2), (4, 2)):
    assert commuting(N, r, False) == 1                                # only scalars
print("Two dual charges: r-1 Hamiltonians of range r, no strictly local one")

# the chain of arXiv:2611.03164 is two such chains, exchanged by U_s (ring of three sites, without the qubits)
n, w = 3, np.exp(2j * np.pi / 3)
words = np.array(list(itertools.product(range(3), repeat=2 * n)))
place = 3 ** np.arange(2 * n)[::-1]


def weyl(shift, clock):
    """prod X^shift Z^clock on the sites (A_1..A_n, B_1..B_n), with X|a> = |a+1>."""
    M = np.zeros((3 ** (2 * n),) * 2, complex)
    M[((words + np.array(shift)) % 3) @ place, np.arange(3 ** (2 * n))] = w ** (words @ np.array(clock))
    return M


def unit(j, v=1):
    e = [0] * (2 * n)
    e[j] = v
    return np.array(e)


zero = np.zeros(2 * n, int)
T1 = [weyl(unit(n + j), zero) for j in range(n)]
V1 = [weyl(unit(j), unit(n + (j - 1) % n) - unit(n + j)) for j in range(n)]
T2 = [weyl(-unit(n + j), unit(j) - unit((j + 1) % n)) for j in range(n)]
V2 = [weyl(unit(j), zero) for j in range(n)]
for a in T1 + V1:
    for b in T2 + V2:
        assert np.allclose(a @ b, b @ a)
a, b = words[:, :n], words[:, n:]
phase = w ** (b * (a - np.roll(a, -1, axis=1))).sum(1)
reflect = np.zeros((3 ** (2 * n),) * 2)
reflect[np.concatenate([a, -b % 3], axis=1) @ place, np.arange(3 ** (2 * n))] = 1
Us = phase[:, None] * reflect * phase.conj()[None]
images = [[next(k for k, y in enumerate(target) if np.allclose(Us @ x @ Us.conj().T, y)) for x in source]
          for source, target in ((T1, T2), (V2, V1))]
assert images == [[0, 1, 2], [0, 1, 2]]
print("The span chain of 2611.03164 is a pair of commuting copies exchanged by U_s")

# ------------ duality and anomaly: counting vacua for a self-dual chain with a dihedral symmetry
# a reflection fixes one point of G/<s> and none of G; duality needs as many fixed points as pairs
for m in range(3, 40, 2):
    solutions = [(x, y) for x in range(30) for y in range(30) if x + y and x == x * (m - 1) // 2 + y * m]
    assert bool(solutions) == (m == 3)
print("Self-dual chains with an anomalous dihedral group: a finite band only for the group of order six")


# ------------ duality without twisted sectors does not preserve the gap
def ising(n, zz, x):
    s = np.arange(2**n)
    M = np.zeros((2**n, 2**n))
    for j in range(n):
        M[s, s] += zz * (1 - 2 * ((s >> j) & 1)) * (1 - 2 * ((s >> ((j + 1) % n)) & 1))
        M[s ^ (1 << j), s] += x
    return np.linalg.eigvalsh(M)


for n in (5, 7, 9):
    frustrated, dual = ising(n, 1, 0.4), ising(n, 0.4, 1)
    assert n * n * (frustrated[1] - frustrated[0]) < 6.5 and dual[1] - dual[0] > 1.2
print("Odd rings: the dual of a gapped chain has a gap of order 1/n^2")


# ------------ a non-semisimple symmetry with many interacting chains
def fermions(n):
    lower, sign = np.array([[0, 1.0], [0, 0]]), np.diag([1.0, -1.0])
    out = []
    for j in range(n):
        M = np.eye(1)
        for i in range(n):
            M = np.kron(M, sign if i < j else lower if i == j else np.eye(2))
        out.append(M)
    return out


for n in range(2, 5):
    c = sum(fermions(n))
    parity = np.diag([(-1.0) ** bin(i).count("1") for i in range(2**n)])
    K = np.vstack([np.kron(A, np.eye(2**n)) - np.kron(np.eye(2**n), A.T) for A in (c, c.T, parity)])
    assert 4**n - np.linalg.matrix_rank(K) == 4 ** (n - 1) // 2
gaps = []
for n in (5, 7, 9):
    c = fermions(n)
    d = [c[j] - c[j + 1] for j in range(n - 1)]
    m = [x.T @ x for x in d]
    V = sum(m[j] @ m[j + 1] for j in range(n - 2))
    h = sum(m) + 0.75 * (V + V.T)
    c0 = sum(c)
    assert np.allclose(h @ c0, c0 @ h)
    e = np.linalg.eigvalsh(h)
    assert abs(e[1] - e[0]) < 1e-9                                    # every level is double
    gaps.append(e[2] - e[0])
assert max(n * g for n, g in zip((5, 7, 9), gaps)) < 0.5                # bounded n*gap; the gap itself oscillates with n
print("Fermion shift symmetry: 4^(r-1)/2 local operators on r sites, interacting gaps", np.round(gaps, 4))
print("all checks passed")
