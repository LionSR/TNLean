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


def check_isometry(fine, coarse):
    """Recover the isometry on the physical legs at blocking length two."""
    d = fine[0].shape[0]
    words = [x @ y for x, y in product(fine, repeat=2)]
    u, s, _ = np.linalg.svd(columns(coarse), full_matrices=False)
    r = np.count_nonzero(s > 1e-9)
    basis = u[:, :r] * s[:r]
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
    pos = 0
    slices = []
    ensemble = []
    for i, (m, d) in enumerate(zip(sizes, logical)):
        block = [change[:, pos + j*d:pos + (j+1)*d] for j in range(m)]
        slices.append(block)
        pos += m * d
        phase = np.exp(2j * np.pi * np.outer(np.arange(m), np.arange(m)) / m)
        ensemble.append([sum(a[i][j] * row[j] * block[j] for j in range(m)) for row in phase])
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
    time = min(range(1, period + 1), key=cost)
    fine = []
    for i in indices:
        src = perm[i]
        for b, c, t in coupling(sizes[i], w[src]):
            amp = np.sqrt(float(t / w[src][c]))
            fine.append(amp * ensemble[i][b] @ u[i] @ adj(slices[src][c]))
    if transient:
        # A single filter after the selected future time, including its zero columns.
        lift = np.zeros((dim, dim), dtype=complex)
        for i in indices:
            j, t = path(i, time - 1)
            lift += ensemble[j][0] @ adj(t) @ adj(slices[i][0]) / a[i][0]
        fine.extend(lift @ k for k in projected(time)[1])
    r = rank(fine)
    if r < len(fine):
        u0, s0, _ = np.linalg.svd(columns(fine), full_matrices=False)
        reduced = (u0[:, :r] * s0[:r]).T.reshape(r, dim, dim)
        close(superoperator(fine), superoperator(reduced))
        fine = reduced
    assert r <= 2 * sum(sizes) - len(sizes) + cost(time)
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
        assert r <= s
        if n >= 2:
            close(power, superoperator(target))
        if n == 2:
            check_isometry(fine, target)
            print(f"{name:22} D={dim:2}  fine={r:2}  square={s:3}  filter time={time}")
    return r


def check_obstruction(k):
    """Check the explicit idempotent and a combination attaining the rank threshold."""
    dim, n, m = 8*k, 2*k, 6*k
    project = np.diag([1.0]*m + [0.0]*n)
    roots = np.exp(2j * np.pi * np.arange(n) / n)
    family = [project]
    for offset in range(4*k):
        for j in range(k):
            b = np.zeros((dim, dim), dtype=complex)
            b[offset + np.arange(n), m + np.arange(n)] = roots**j / (2*k)
            family.append(b)
    close(sum(adj(b) @ b for b in family), np.eye(dim))
    e = superoperator(family)
    close(e @ e, e)
    assert rank(family) == 4*k*k + 1
    poly = np.polynomial.polynomial.polyfromroots(roots[:k-1])
    codeword = sum(x * b for x, b in zip(poly, family[1:k+1]))
    assert np.linalg.matrix_rank(codeword, tol=1e-9) == k + 1
    print(f"transient obstruction  D={dim:2}  rank={len(family):2}  minimum={k+1}")


if __name__ == "__main__":
    assert check_dynamics("uniform reset", [[1]*4], [1], [0]) == 4
    assert check_dynamics("nonuniform reset", [[1, 2, 4, 8]], [1], [0]) == 7
    check_dynamics("five sectors", [[1], [2, 3], [5, 2], [1], [1]], [1]*5, [1, 2, 3, 4, 0])
    check_dynamics("six sectors", [[1], [2, 3, 1], [3, 4, 2, 1], [1, 2, 1], [1], [1]],
                   [1]*6, [1, 2, 3, 4, 5, 0])
    check_dynamics("logical rotations", [[1, 2], [1], [1, 2, 6], [1]], [2, 2, 2, 3], [1, 2, 0, 3])
    check_dynamics("transient instrument", [[1], [2, 1], [1, 2, 4]],
                   [2, 2, 2], [1, 2, 0], transient=2, branch_counts=[3, 1, 2])
    for size in (1, 2, 3):
        check_obstruction(size)
