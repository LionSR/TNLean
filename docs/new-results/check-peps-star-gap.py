"""Finite checks for the star gap estimate, using only NumPy.

From the repository root run
    OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-star-gap.py
"""

from math import prod
import numpy as np


def incident_lists(edges):
    n = 1 + max(max(edge) for edge in edges)
    return [[e for e, edge in enumerate(edges) if v in edge] for v in range(n)]


def edge_projection(sites, ports, i, j, e):
    """Contract just the common leg. The other columns are open boundary labels."""
    def tensor(v):
        return sites[v].reshape(-1, *([2] * len(ports[v])))

    axes = ([1 + ports[i].index(e)], [1 + ports[j].index(e)])
    region = np.tensordot(tensor(i), tensor(j), axes=axes)
    dim = len(sites[i]) * len(sites[j])
    mat = np.moveaxis(region, len(ports[i]), 1).reshape(dim, -1)
    q, r = np.linalg.qr(mat)
    assert np.min(np.abs(np.diag(r))) > 1e-9
    return np.eye(dim) - q @ q.conj().T


def place(op, i, j, dims):
    """Embed a two-site matrix by a basis permutation."""
    order = [i, j] + [v for v in range(len(dims)) if v not in (i, j)]
    basis = np.arange(prod(dims)).reshape(dims).transpose(order).ravel()
    inv = np.argsort(basis)
    return np.kron(op, np.eye(len(basis) // len(op)))[np.ix_(inv, inv)]


def contract(sites, ports, bond_count):
    # Virtual indices are paired *without* conjugation.
    args = []
    physical = []
    for v, a in enumerate(sites):
        physical.append(v + bond_count)
        args.extend([a.reshape(-1, *([2] * len(ports[v]))), [physical[-1], *ports[v]]])
    state = np.einsum(*args, physical, optimize=True).ravel()
    assert np.linalg.norm(state) > 1e-10
    return state / np.linalg.norm(state)


def star(n, q):
    return n * q / (n - 1 + q)


def check_gap(terms, edges, ports, qs, state):
    for v, es in enumerate(ports):
        local = sum(terms[e] for e in es)
        g = star(len(es), qs[v])
        assert np.linalg.eigvalsh(local @ local - g * local)[0] > -1e-8
    bound = min(star(len(ports[i]), qs[i]) + star(len(ports[j]), qs[j]) - 1
                for i, j in edges)
    h = sum(terms)
    assert np.linalg.norm(h @ state) < 1e-8
    eig = np.linalg.eigvalsh(h)
    assert abs(eig[0]) < 1e-8 and eig[1] > 1e-8 and eig[1] >= bound - 1e-8
    return eig[1], bound


def check_random(edges, qs, extra, seed):
    """Independent open contractions for tall rectangular tensors on a graph with cycles."""
    rng = np.random.default_rng(seed)

    def iso(m, n):
        z = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))
        return np.linalg.qr(z)[0]

    ports = incident_lists(edges)
    dims = [2 ** len(p) + k for p, k in zip(ports, extra, strict=True)]
    sites, ref, inv = [], [], []
    for v, d in enumerate(dims):
        b = 2 ** len(ports[v])
        u, w = iso(d, d), iso(b, b)
        sv = np.linspace(np.sqrt(qs[v]), 1, b)
        sites.append((u[:, :b] * sv) @ w)
        ref.append(u[:, :b] @ w)
        inv.append((u * np.r_[1 / sv, np.ones(d - b)]) @ u.conj().T)
        np.testing.assert_allclose(inv[-1] @ sites[-1], ref[-1], atol=1e-12)
    state = contract(sites, ports, len(edges))
    projectors, deformed = [], []
    for e, (i, j) in enumerate(edges):
        p = edge_projection(sites, ports, i, j, e)
        k = edge_projection(ref, ports, i, j, e)
        t = np.kron(inv[i], inv[j])
        conjugated = t @ k @ t
        assert np.linalg.norm(p @ conjugated - conjugated) < 1e-9
        assert np.linalg.eigvalsh(conjugated - p)[0] > -1e-9
        projectors.append(place(p, i, j, dims))
        deformed.append(place(conjugated, i, j, dims))
    gap, bound = check_gap(projectors, edges, ports, qs, state)
    other, _ = check_gap(deformed, edges, ports, qs, state)
    print(f"{edges}  bound {bound:.8f}  projection gap {gap:.8f}  deformed gap {other:.8f}")


def check_sharp(n, q):
    """A central rank-one perturbation and almost rank-one leaf maps."""
    u = np.zeros(2 ** n)
    u[2 ** np.arange(n)] = n ** -0.5
    center = np.sqrt(q) * np.eye(len(u)) + (1 - np.sqrt(q)) * np.outer(u, u)
    edges = [(0, i + 1) for i in range(n)]
    ports = incident_lists(edges)
    dims = [2 ** n] + [2] * n
    gaps = []
    for s in (1., 0.1, 0.01, 0.001):
        sites = [center] + [np.diag([1., s])] * n
        state = contract(sites, ports, n)
        ps = [place(edge_projection(sites, ports, 0, j, e), 0, j, dims)
              for e, (_, j) in enumerate(edges)]
        gap, bound = check_gap(ps, edges, ports, [q] + [s * s] * n, state)
        np.testing.assert_allclose(bound, star(n, q))
        # The trial vector has the uniform single excitation at the center.
        trial = np.kron(u, np.eye(1, len(u))[0])
        assert abs(np.vdot(trial, state)) < 1e-12
        upper = n * q * (1 + n * s**2) / (n - 1 + q + n * q * s**2)
        np.testing.assert_allclose(np.vdot(trial, sum(ps) @ trial), upper, atol=1e-10)
        assert gap <= upper + 1e-9
        gaps.append(gap)
    assert abs(gaps[-1] - bound) < 1e-5
    print(f"star {n}  bound {bound:.8f}  gaps " + "  ".join(f"{g:.8f}" for g in gaps))


if __name__ == "__main__":
    check_random([(0, 1), (1, 2), (2, 3), (3, 0)], [.48, .56, .47, .71], [1, 0, 0, 0], 32)
    check_random([(0, 1), (1, 2), (2, 0), (0, 3)], [.5, .72, .46, .04], [0, 0, 0, 1], 93)
    for size in (2, 3, 4):
        check_sharp(size, .37)
