"""Independent checks for peripheral-refinement.md. Requires Python 3.10+ and NumPy.

Run from the repository root with
OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peripheral-refinement.py

Column-vector Kraus operators act on the left. Superoperators below use
row-major flattening, so they act on all matrix units at once. Only the
transport plan is computed exactly, using fractions. The checks on complex
matrices use double precision. No rank test here replaces a general proof.
"""

from fractions import Fraction
from itertools import product
from math import isqrt

import numpy as np


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-9, atol=1e-9)


def adj(a):
    return a.conj().T


def frame(rng, rows, cols):
    x = rng.standard_normal((rows, cols)) + 1j * rng.standard_normal((rows, cols))
    return np.linalg.qr(x, mode="reduced")[0]


def coupling(rows, weights):
    """Couple a uniform register to the given positive rational distribution."""
    x = [Fraction(1, rows)] * rows
    y = list(weights)
    edges = []
    a = b = 0
    while a < rows and b < len(y):
        t = min(x[a], y[b])
        assert t > 0
        x[a] -= t
        y[b] -= t
        edges.append((a, b, t))
        a += x[a] == 0
        b += y[b] == 0
    assert not any(x + y) and len(edges) <= rows + len(y) - 1
    return edges


def superoperator(family):
    return sum(np.kron(a, a.conj()) for a in family)


def columns(family):
    return np.stack([a.ravel() for a in family], axis=1)


def rank(family):
    return int(np.linalg.matrix_rank(columns(family), tol=1e-9)) if family else 0


def minimal(family):
    """Return a minimal Kraus family with the same Choi matrix."""
    u, s, _ = np.linalg.svd(columns(family), full_matrices=False)
    r = np.count_nonzero(s > 1e-9)
    return list((u[:, :r] * s[:r]).T.reshape(r, *family[0].shape))


def check_ring_compression(fine, coarse, u):
    """Extend the partial isometry even when the compressed alphabet is redundant."""
    b = minimal(coarse)
    b_small = [adj(u) @ x @ u for x in b]
    a = minimal([adj(u) @ x @ u for x in fine])
    r = min(rank(fine), 2*u.shape[0]-1)
    assert len(a) <= r <= len(b) <= r*r
    a.extend([np.zeros_like(a[0])] * (r - len(a)))
    close(sum(adj(x) @ x for x in a), np.eye(u.shape[1]))
    words = [x @ y for x, y in product(a, repeat=2)]
    left, _, right = np.linalg.svd(adj(columns(b_small)) @ columns(words), full_matrices=False)
    v = (left @ right).T
    close(adj(v) @ v, np.eye(len(b)))
    close(columns(b_small) @ v.T, columns(words))
    # Mix the original large matrices, leaving the transient part in place.
    original = np.einsum("ij,jab->iab", v, b)
    close(np.trace(original, axis1=1, axis2=2), np.trace(words, axis1=1, axis2=2))
    close(np.einsum("iab,jba->ij", original, original), np.einsum("iab,jba->ij", words, words))


def check_isometry(fine, coarse):
    """Recover the isometry on the physical legs at blocking length two."""
    d = fine[0].shape[0]
    words = [x @ y for x, y in product(fine, repeat=2)]
    basis = columns(minimal(coarse))
    r = basis.shape[1]
    data = columns(words)
    v = np.linalg.lstsq(basis, data, rcond=1e-10)[0].T
    close(adj(v) @ v, np.eye(r))
    close(basis @ v.T, data)
    # Contract two physical words round a ring before and after the isometry.
    a = data.T.reshape(-1, d, d)
    b = basis.T.reshape(-1, d, d)

    def amplitudes(x):
        return np.einsum("iab,jba->ij", x, x)

    close(amplitudes(a), v @ amplitudes(b) @ v.T)


def coordinates(change, logical, a):
    """Construct the slice isometries and their equal-diagonal Fourier ensemble."""
    pos = 0
    slices = []
    ensemble = []
    for i, (m, d) in enumerate(zip(map(len, a), logical)):
        block = [change[:, pos + j*d:pos + (j+1)*d] for j in range(m)]
        slices.append(block)
        pos += m * d
        phase = np.exp(2j * np.pi * np.outer(np.arange(m), np.arange(m)) / m)
        ensemble.append([sum(a[i][j] * row[j] * block[j] for j in range(m)) for row in phase])
    return slices, ensemble, pos


def graph(m, logical_dim, logical_ops):
    """Construct the dense and sparse channels for a six-cycle with a loop at 5."""
    sizes = [1, m, m, m, 1, 1]
    dim = logical_dim * sum(sizes)
    # The dyadic numerators make all entries positive and give unequal weights.
    weights = [[Fraction(2**a, 2**n - 1) for a in range(n)] for n in sizes]
    amplitudes = [np.sqrt(np.asarray(x, dtype=float)) for x in weights]
    slices, ensemble, _ = coordinates(np.eye(dim), [logical_dim]*6, amplitudes)
    edges = [(j, j+1, 1) for j in range(5)] + [(5, 0, 0.5), (5, 5, 0.5)]
    dense = []
    fine = []
    for j, i, transition in edges:
        for u in logical_ops(j):
            op = np.sqrt(transition) * u
            dense.extend(amp * out @ op @ adj(source)
                         for out, amp in zip(slices[i], amplitudes[i]) for source in slices[j])
            for a, b, t in coupling(sizes[i], weights[j]):
                amp = np.sqrt(float(t / weights[j][b]))
                fine.append(amp * ensemble[i][a] @ op @ adj(slices[j][b]))
    return dense, fine, slices, weights


def check_decaying_graph(m):
    """A primitive branching channel retaining a qubit mode of eigenvalue 1/2."""
    ident = np.eye(2)
    pauli_z = np.diag([1, -1])
    pauli = [ident, np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), pauli_z]
    operations = [np.sqrt(q) * u for q, u in zip([5/8, 1/8, 1/8, 1/8], pauli)]
    dense, fine, slices, weights = graph(m, 2, lambda _: operations)
    dim = dense[0].shape[0]
    assert rank(dense) == len(dense) == 4*(2*m*m + 2*m + 3)
    assert rank(fine) <= len(fine) <= 4*(6*m + 1)
    p = sum(block[0] @ adj(block[0]) for block in slices)
    x = sum(slices[(j+1) % 6][0] @ adj(slices[j][0]) for j in range(6))
    close(x @ adj(x), p)
    close(adj(x) @ x, p)
    close(x @ p, x)
    assert rank(dense + [x]) == len(dense)
    # The stationary sector probabilities are (1,1,1,1,1,2)/7.
    mode = sum((2 if i == 5 else 1) * float(weights[i][a]) * v @ pauli_z @ adj(v)
               for i, block in enumerate(slices) for a, v in enumerate(block)) / 7
    for family in (dense, fine):
        close(sum(adj(a) @ a for a in family), np.eye(dim))
        close(sum(a @ mode @ adj(a) for a in family), mode / 2)
    f, g = map(superoperator, (dense, fine))
    assert np.linalg.norm(g - f) > 1e-6
    fpow, gpow = f, g
    for n in range(2, 7):
        fpow, gpow = fpow @ f, gpow @ g
        close(fpow, gpow)
        close((gpow @ mode.ravel()).reshape(dim, dim), mode / 2**n)
        if n == 2:
            # Reshuffle superoperator indices to obtain the Choi matrix.
            choi = fpow.reshape([dim]*4).transpose(0, 2, 1, 3).reshape(dim**2, dim**2)
            square = np.linalg.matrix_rank(choi, tol=1e-9)
            assert square == 4*(m + 2)**2
            assert rank(fine) <= square < rank(dense)
    print(f"decaying graph         D={dim:2}  supplied={rank(dense)}  fine={rank(fine)}"
          f"  square={square}  mode=1/2")


def check_singular_graph(m):
    """A qutrit example in which all combinations of the logical operators are singular."""
    basis = np.eye(3)
    skew = [(np.outer(basis[i], basis[j]) - np.outer(basis[j], basis[i])) / np.sqrt(2)
            for i in range(3) for j in range(i)]
    close(sum(x @ adj(x) for x in skew), basis)
    close(sum(adj(x) @ x for x in skew), basis)
    # Only the edge from sector 4 to sector 5 uses skew-symmetric Kraus matrices.
    dense, fine, slices, weights = graph(m, 3, lambda j: skew if j == 4 else [basis])
    dim = dense[0].shape[0]
    assert rank(dense) == len(dense) == 2*m*m + 2*m + 5
    assert rank(fine) <= len(fine) <= 6*m + 3

    # Real eigenvalue in (1/2,1) for a skew-symmetric logical observable.
    roots = np.roots([1, -0.5, 0, 0, 0, 0, -0.25])
    r, = [v.real for v in roots if abs(v.imag) < 1e-9 and 0.5 < v.real < 1]
    coeff = [r**(-i) for i in range(5)] + [2*r]
    mode = sum(coeff[i] * float(weights[i][a]) * v @ (1j*skew[0]) @ adj(v)
               for i, block in enumerate(slices) for a, v in enumerate(block))
    for family in (dense, fine):
        close(sum(adj(x) @ x for x in family), np.eye(dim))
        close(sum(x @ mode @ adj(x) for x in family), r * mode)

    # Compare F², GF and G² on their combined support, dropping zero rows
    # before matrix multiplication to keep the memory cost low.
    def words(left, right):
        return columns([w for a, b in product(left, right) if (w := a @ b).any()])

    matrices = [words(dense, dense), words(fine, dense), words(fine, fine)]
    mask = np.logical_or.reduce([b.any(axis=1) for b in matrices])
    a, b, c = [u[mask] for u in matrices]
    close(a @ adj(a), b @ adj(b))
    close(a @ adj(a), c @ adj(c))
    square = np.linalg.matrix_rank(a, tol=1e-9)
    assert square == (m + 2)*(m + 4)
    assert rank(fine) <= square < rank(dense)
    print(f"singular logical span  D={dim:2}  supplied={rank(dense)}  fine={rank(fine)}"
          f"  square={square}  mode={r:.6f}")


def check_dynamics(name, weights, logical, perm, transient=0, branch_counts=None):
    """Build dense asymptotic maps directly and compare with the sparse recipe."""
    rng = np.random.default_rng(7102026)
    sizes = list(map(len, weights))
    indices = range(len(sizes))
    assert sorted(perm) == list(indices)
    assert all(logical[i] == logical[perm[i]] > 0 for i in indices)
    w = [[Fraction(x, sum(s)) for x in s] for s in weights]
    a = [np.sqrt(np.array(x, dtype=float)) for x in w]
    dim = sum(m * d for m, d in zip(sizes, logical)) + transient
    change = frame(rng, dim, dim)
    u = [frame(rng, d, d) for d in logical]
    slices, ensemble, pos = coordinates(change, logical, a)
    jmat = change[:, pos:]
    # A general trace-preserving instrument on the transient input.
    instrument = [[] for _ in indices]
    if transient:
        rows = sum(d*r for d, r in zip(logical, branch_counts))
        c = frame(rng, rows, transient)
        pos = 0
        for i, r in enumerate(branch_counts):
            d = logical[i]
            instrument[i] = list(c[pos:pos+r*d].reshape(r, d, transient))
            pos += r*d

    def path(i, n):
        t = np.eye(logical[i])
        for _ in range(n):
            t = t @ u[i]
            i = perm[i]
        return i, t

    def projected(n):
        recurrent, rest = [], []
        for i in indices:
            src, t = path(i, n)
            for b, output in enumerate(slices[i]):
                op = a[i][b] * output @ t
                recurrent.extend(op @ adj(x) for x in slices[src])
                rest.extend(op @ x @ adj(jmat) for x in instrument[src])
        return recurrent, rest

    def cost(n):
        return sum(sizes[i] * rank(instrument[path(i, n)[0]]) for i in indices)

    period = 1
    while any(path(i, period)[0] != i for i in indices):
        period += 1
    fine = []
    for i in indices:
        src = perm[i]
        for b, c, t in coupling(sizes[i], w[src]):
            amp = np.sqrt(float(t / w[src][c]))
            fine.append(amp * ensemble[i][b] @ u[i] @ adj(slices[src][c]))
    if transient:
        # At step one all branches can use the same register of labels.
        # The next step reads only diagonal blocks in the noise basis.
        shared = max(map(len, instrument))
        for k in range(shared):
            fine.append(sum(ensemble[i][0] @ u[i] @ instrument[perm[i]][k] @ adj(jmat)
                            for i in indices if k < len(instrument[perm[i]])))
    r = rank(fine)
    if r < len(fine):
        reduced = minimal(fine)
        close(superoperator(fine), superoperator(reduced))
        fine = reduced
    assert r <= 2 * sum(sizes) - len(sizes) + max(map(rank, instrument))
    close(sum(adj(x) @ x for x in fine), np.eye(dim))
    g = superoperator(fine)
    project = superoperator(sum(projected(0), []))
    first = superoperator(sum(projected(1), []))
    close(project @ project, project)
    close(g @ project, first)
    close(project @ g, first)
    power = np.eye(dim**2)
    for n in range(1, max(6, period) + 1):
        power = power @ g
        corner, rest = projected(n)
        target = corner + rest
        s = rank(target)
        assert s == sum(sizes[i] * sizes[path(i, n)[0]] for i in indices) + cost(n)
        # Recover every transient branch with just one filter from any later power.
        for i in indices:
            src, t = path(i, n)
            extract = adj(t) @ adj(slices[i][0]) / a[i][0]
            if transient:
                close(superoperator([extract @ x @ jmat for x in rest]),
                      superoperator(instrument[src]))
        assert r <= s
        if n >= 2:
            close(power, superoperator(target))
        if n == 2:
            check_isometry(fine, target)
            check_ring_compression(fine, target, change[:, :dim-transient])
            print(f"{name:22} D={dim:2}  fine={r:2}  square={s:3}  labels shared={max(map(rank, instrument))}")
    return r


def paired_reset(weights, rng):
    """Real sign measurement with paired imaginary superpositions in the eigenbasis."""
    d = len(weights)
    n = 1 << (d-1).bit_length()
    assert d <= n <= 2*d-2
    signs = np.ones((1, 1))
    while len(signs) < n:
        signs = np.block([[signs, signs], [signs, -signs]])
    change = frame(rng, d, d)
    measurement = change @ signs[:d] / np.sqrt(n)
    close(measurement @ adj(measurement), np.eye(d))
    target = np.array(weights, dtype=float) / sum(weights)
    rho = (change * target) @ adj(change)
    mass = {j: Fraction(n*v, sum(weights)) for j, v in enumerate(weights)}
    family = []
    rows = [Fraction(0)]*n

    def prepare(outcome, weight, state):
        rows[outcome] += weight
        close(abs(adj(measurement) @ state)**2, np.ones(n)/n)
        family.append(np.sqrt(float(weight))*np.outer(state, measurement[:, outcome].conj()))

    remaining = n
    while remaining >= len(mass):
        ordered = sorted(mass, key=mass.get)
        i = ordered[-1]
        j = ordered[0] if mass[i] >= 2 else ordered[-2]
        y = mass.pop(j)
        assert 0 <= y <= 2 and mass[i] + y >= 2
        mass[i] -= 2 - y
        a, b = np.sqrt(1-float(y/2)), np.sqrt(float(y/2))
        for sign in (1j, -1j):
            remaining -= 1
            prepare(remaining, Fraction(1), a*change[:, i]+sign*b*change[:, j])
        assert sum(mass.values()) == remaining <= 2*len(mass)-2

    if remaining:
        active = [i for i in mass if mass[i]]
        for row, col, t in coupling(remaining, [mass[i]/remaining for i in active]):
            prepare(row, remaining*t, change[:, active[col]])
    assert rows == [1]*n and len(family) <= 2*d-2
    close(sum(adj(x) @ x for x in family), np.eye(d))
    g = superoperator(family)
    close(g @ rho.ravel(), rho.ravel())
    close(g @ g, np.outer(rho.ravel(), np.eye(d).ravel()))
    return len(family)


def check_paired_resets():
    """Exercise both pair choices, exact zeros, degenerate spectra and residual coupling."""
    rng = np.random.default_rng(7022026)
    counts = []
    for d in range(2, 13):
        cases = [[1]*d, [1]+[0]*(d-1), [10**6]+[1]*(d-1), [2**j for j in range(d)]]
        cases += [rng.integers(1, 100, size=d).tolist() for _ in range(4)]
        for weights in cases:
            count = paired_reset(weights, rng)
            if d == 7:
                counts.append(count)
    assert max(counts) <= 12
    print(f"paired resets          D=2..12  spectra=88  D=7 max labels={max(counts)}")



def check_jump(h, t):
    """Reduce the full-rank coherent corner without changing its powers from time two."""
    rng = np.random.default_rng(12192026)
    dim = h + t
    change = frame(rng, dim, dim)
    u, j = change[:, :h], change[:, h:]
    v = frame(rng, h, h)
    b = list(frame(rng, t*h*h, t).reshape(t*h, h, t))
    w = np.zeros((t, t))
    w[0, 1] = 1
    direction = [adj(v) @ x @ w for x in b]
    cb = columns(b) @ adj(columns(b))
    cl = columns(direction) @ adj(columns(direction))
    eig, basis = np.linalg.eigh(cb)
    assert eig.min() > 0
    invsqrt = (basis / np.sqrt(eig)) @ adj(basis)
    ratio = 1 / np.linalg.eigvalsh(invsqrt @ cl @ invsqrt).max()
    eig, basis = np.linalg.eigh(cb - ratio * cl)
    assert abs(eig.min()) < 1e-10
    c = [np.sqrt(x) * y.reshape(h, t) for x, y in zip(eig, basis.T) if x > 1e-10]
    z = np.sqrt(ratio) * w
    close(z @ z, np.zeros((t, t)))
    close(superoperator([v @ x for x in c] + [x @ z for x in c]),
          superoperator([v @ x for x in b]))
    g0 = [u @ v @ adj(u)] + [u @ x @ adj(j) for x in b]
    g = [g0[0] + j @ z @ adj(j)] + [u @ x @ adj(j) for x in c]
    close(sum(adj(x) @ x for x in g), np.eye(dim))
    one, two = superoperator(g), superoperator(g0)
    assert np.linalg.norm(one - two) > 1e-8
    for n in range(2, 7):
        close(np.linalg.matrix_power(one, n), np.linalg.matrix_power(two, n))
    assert rank(g0) == h*t + 1 and rank(g) <= h*t
    check_isometry(g, [x @ y for x, y in product(g0, repeat=2)])
    print(f"transient jump         D={dim:2}  initial={rank(g0):2}  final={rank(g):2}")


def check_obstruction(dim):
    """Verify the idempotent and the single missing direction on the rectangular corner."""
    h, t = dim - dim//2, dim//2
    assert h >= t >= 2
    project = np.diag([1.0]*h + [0.0]*t)
    roots = np.exp(2j * np.pi * np.arange(t) / t)
    shifts = []
    for offset, phase in product(range(h), range(t)):
        b = np.zeros((dim, dim), dtype=complex)
        b[(offset + np.arange(t)) % h, h + np.arange(t)] = roots**phase
        close(adj(b) @ b, np.eye(dim) - project)
        shifts.append(b)
    close(adj(columns(shifts)) @ columns(shifts), t * np.eye(h*t))
    missing = shifts[0]
    family = [project] + [b / np.sqrt(h*t-1) for b in shifts[1:]]
    close(sum(adj(b) @ b for b in family), np.eye(dim))
    close(adj(missing) @ missing, np.eye(dim) - project)
    close(adj(missing.ravel()) @ columns(family), np.zeros(h*t))
    e = superoperator(family)
    close(e @ e, e)
    assert rank(family) == h*t == dim**2//4
    assert np.linalg.matrix_rank(sum(b @ adj(b) for b in family), tol=1e-9) == h
    # Here the active part is the identity channel on dimension h.
    # A single nonzero matrix and the minimum number of empty slots suffice.
    r = 1 + isqrt(h*t - 1)
    a = [np.eye(h)] + [np.zeros((h, h)) for _ in range(r-1)]
    words = [x @ y for x, y in product(a, repeat=2)]
    # For an embedding with the first label fixed the compressed products agree exactly.
    fixed = np.eye(r*r, h*t)
    mixed = np.einsum("ij,jab->iab", fixed, family)
    close(np.array(words), mixed[:, :h, :h])
    close(np.einsum("iab,jba->ij", mixed, mixed), np.einsum("iab,jba->ij", words, words))
    assert (r-1)**2 < len(family) <= r**2
    print(f"transient obstruction  D={dim:2}  rank={len(family):2}  ring letters={r}")


if __name__ == "__main__":
    assert check_dynamics("uniform reset", [[1]*4], [1], [0]) == 4
    assert check_dynamics("nonuniform reset", [[1, 2, 4, 8]], [1], [0]) == 7
    check_dynamics("five sectors", [[1], [2, 3], [5, 2], [1], [1]], [1]*5, [1, 2, 3, 4, 0])
    check_dynamics("six sectors", [[1], [2, 3, 1], [3, 4, 2, 1], [1, 2, 1], [1], [1]],
                   [1]*6, [1, 2, 3, 4, 5, 0])
    check_dynamics("logical rotations", [[1, 2], [1], [1, 2, 6], [1]], [2, 2, 2, 3], [1, 2, 0, 3])
    check_dynamics("transient instrument", [[1], [2, 1], [1, 2, 4]],
                   [2, 2, 2], [1, 2, 0], transient=2, branch_counts=[3, 1, 2])
    check_paired_resets()
    check_decaying_graph(3)
    check_singular_graph(5)
    for shape in ((4, 4), (5, 4), (2, 3)):
        check_jump(*shape)
    for size in (4, 5, 7, 8, 9, 12, 15):
        check_obstruction(size)
