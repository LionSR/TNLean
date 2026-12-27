"""Finite checks for docs/new-results/ordered-spin-refinements.md (Python 3 + NumPy)."""

from collections import Counter
from itertools import product

import numpy as np

from check_ferromagnetic_mtp2 import TOL, covariance, entropy, g, mtp2, thresholds, words


def displacement_checks(shape, periodic):
    """Exhaust every region, including empty cuts. Count simple edges once."""
    sites = list(product(*(range(n) for n in shape)))
    pairs = {}
    edges = [set() for _ in shape]
    for i, x in enumerate(sites):
        for j, y in enumerate(sites):
            if i == j:
                continue
            z = tuple(b - a for a, b in zip(x, y))
            if periodic:
                z = tuple(r % n if 2 * (r % n) <= n else r % n - n
                          for r, n in zip(z, shape))
            pairs[i, j] = z
            if sum(map(abs, z)) == 1:
                k = next(k for k, r in enumerate(z) if r)
                edges[k].add(tuple(sorted((i, j))))
    displacements = set(pairs.values())
    total = 0
    for cut in product((False, True), repeat=len(sites)):
        boundary = [sum(cut[i] != cut[j] for i, j in axis) for axis in edges]
        counts = Counter(z for (i, j), z in pairs.items() if cut[i] and not cut[j])
        for z in displacements:
            assert counts[z] <= sum(abs(r) * b for r, b in zip(z, boundary))
            total += 1
    return total


def shell_check(p, q, shell_sites, inner_sites, outer_sites):
    """Orthogonally assemble the top singular term in each shell sector."""
    assert mtp2(p.ravel(), q, shell_sites + inner_sites + outer_sites)
    a, b = thresholds(q, inner_sites), thresholds(q, outer_sites)
    blocks = p.reshape(q**shell_sites, len(a), len(b))
    cov = covariance(blocks.sum(axis=0), a, b)
    avg_cov = np.zeros_like(cov)
    avg_entropy = mass = 0.0
    trial = np.zeros_like(blocks)
    for s, block in enumerate(blocks):
        weight = block.sum()
        if weight == 0:
            continue
        avg_cov += weight * covariance(block / weight, a, b)
        avg_entropy += weight * entropy(np.sqrt(block / weight))
        u, singular, v = np.linalg.svd(np.sqrt(block), full_matrices=False)
        trial[s] = np.outer(u[:, 0], v[0]) * singular[0]
        mass += singular[0] ** 2
    trial /= np.linalg.norm(trial)
    assert np.linalg.matrix_rank(trial.reshape(-1, len(b)), tol=TOL) <= len(trial)
    error2 = 1 - np.vdot(trial, np.sqrt(blocks)) ** 2
    assert abs(error2 - (1 - mass)) <= TOL
    assert (avg_cov <= cov + TOL).all()
    assert error2 <= np.log(2) * avg_entropy + TOL
    assert avg_entropy <= g(cov.sum(axis=1)).sum() + TOL


def shells():
    # Chain support 000 < 011 < 111. A rare shell has larger conditional covariance.
    p = np.zeros(8)
    p[[0, 3, 7]] = [0.05, 0.05, 0.90]
    assert 0.1 * 0.25 < 0.95 * 0.05 < 0.25
    shell_check(p, 2, 1, 1, 1)
    # Two forbidden shell assignments, and nontrivial truncation at positive mass.
    sparse = np.zeros((4, 4, 4))
    sparse[0, 0, 0] = sparse[0, 3, 3] = 0.05
    sparse[3, 3, 3] = 0.9
    shell_check(sparse, 2, 2, 2, 2)
    for q in (2, 3):
        x = words(q, 5) / (q - 1)
        p = np.exp(0.8 * x.sum(axis=1) ** 2 / 5 - x @ np.arange(5) / 4)
        shell_check(p / p.sum(), q, 1, 2, 2)


def ising(J, h, rates):
    """Open chain. Compare elementary cylinder weights to exact diagonalization."""
    spins = 2 * words(2, len(h)) - 1
    energy = -(spins[:, :-1] * spins[:, 1:]) @ J - spins @ h
    same = spins[:, None, :] == spins[None, :, :]
    flip = ((~same).sum(axis=2) == 1) * ((~same) @ rates)
    energies, basis = np.linalg.eigh(np.diag(energy) - flip)
    assert energies[1] > energies[0] + TOL
    beta = 1.3
    exact = (basis**2) @ np.exp(-beta * energies)
    exact /= exact.sum()
    laws = []
    errors = []
    for n in (3, 12, 48):
        tau = beta / n
        k = -0.5 * np.log(np.tanh(tau * rates))
        vertical = np.where(same, np.cosh(tau * rates), np.sinh(tau * rates)).prod(axis=2)
        # Same kernel up to a configuration-independent factor.
        classical = np.exp((spins * k) @ spins.T)
        assert np.allclose(vertical / vertical[0, 0], classical / classical[0, 0], atol=TOL, rtol=0)
        transfer = np.exp(-tau * (energy - energies[0]))[:, None] * vertical
        diagonal = np.diag(np.linalg.matrix_power(transfer, n))
        laws.append(diagonal / diagonal.sum())
        errors.append(np.linalg.norm(laws[-1] - exact, 1))
    assert errors[2] < errors[1] < errors[0]
    laws += [exact, basis[:, 0] ** 2]
    for p in laws:
        assert mtp2(p, 2, len(h))
        mean = p @ spins
        pair = (spins.T * p) @ spins
        cov = pair - np.outer(mean, mean)
        bits = (spins + 1) / 2
        assert np.allclose(cov, 4 * ((bits.T * p) @ bits - np.outer(p @ bits, p @ bits)))
        yield pair, cov


def cylinders():
    J, R = np.array([0.1, 0.6]), np.array([0.75, 0.75])
    rates = np.array([1.6, 2.2, 1.9])
    zero = np.zeros(3)
    reference = list(ising(R, zero, np.full(3, 1.5)))
    middle = list(ising(J, zero, rates))
    for signs in product((-1, 1), repeat=3):
        signed = ising(J, np.array([0.3, 1.7, 0.9]) * signs, rates)
        for (_, cov), (pair, _), (bound, _) in zip(signed, middle, reference, strict=True):
            assert (cov <= pair + TOL).all() and (pair <= bound + TOL).all()


def kernel_checks():
    def good(generator, q, n):
        e, u = np.linalg.eigh(generator)
        kernel = (u * np.exp(0.01 * e)) @ u.T
        return mtp2(kernel.ravel(), q, 2 * n)

    X = np.array([[0.0, 1.0], [1.0, 0.0]])
    Z, eye = np.diag([-1.0, 1.0]), np.eye(2)
    single = np.kron(X, eye) + np.kron(eye, X)
    assert good(single + np.kron(Z, Z) - np.kron(Z, eye), 2, 2)
    assert not good(single - np.kron(Z, Z), 2, 2)
    assert not good(np.kron(X, np.diag([1.0, 2.0])), 2, 2)
    assert not good(np.fliplr(np.eye(3)), 3, 1)
    double = single + 0.4 * np.kron(X, X)
    assert not good(double, 2, 2)
    e, u = np.linalg.eigh(double)
    assert e[-1] > e[-2] + TOL and abs(u[:, -1].sum()) > 2 - TOL
    assert mtp2(u[:, -1] ** 2, 2, 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    for shape in ((3, 3), (2, 4), (1, 2, 3)):
        for periodic in (False, True):
            n = displacement_checks(shape, periodic)
            print(shape, "torus" if periodic else "box", n, "directional bounds")
    shells()
    cylinders()
    kernel_checks()
    print("Passed shell, signed-field cylinder, ground-state and heat-kernel fixtures")
