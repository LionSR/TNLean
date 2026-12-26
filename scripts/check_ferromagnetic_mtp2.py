"""Numerical checks for docs/new-results/ferromagnetic-mtp2-area-law.md.

Run with Python 3 and NumPy. These small dense calculations are independent
of the Lean proofs. Use --samples 332 for a larger deterministic sweep.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import product

import numpy as np


TOL = 3e-9


@cache
def words(q, n):
    return np.array(list(product(range(q), repeat=n)))


@cache
def thresholds(q, n):
    return (words(q, n)[:, :, None] >= np.arange(1, q)).reshape(q**n, -1).astype(float)


@cache
def meet_join(q, n):
    x = words(q, n)
    place = q ** np.arange(n - 1, -1, -1)
    return tuple(op(x[:, None], x[None, :]) @ place for op in (np.minimum, np.maximum))


def mtp2(p, q, n):
    meet, join = meet_join(q, n)
    return (p >= 0).all() and (p[meet] * p[join] + 1e-14 >= np.outer(p, p)).all()


def entropy(amplitudes):
    spectrum = np.linalg.svd(amplitudes, compute_uv=False) ** 2
    spectrum = spectrum[spectrum > 0]
    return -spectrum @ np.log2(spectrum)


def g(u):
    v = np.clip(2 * u, 0, 0.5)
    w = np.where(v == 0, 1, v)
    return -v * np.log2(w) - (1 - v) * np.log2(1 - v)


def covariance(p, a, b):
    return a.T @ p @ b - np.outer(p.sum(axis=1) @ a, p.sum(axis=0) @ b)


def check_cut(p, a, b, counts):
    """Split A rows by threshold, keeping the conditional B *quantum* mixtures."""
    cov = covariance(p, a, b)
    assert np.min(cov) >= -TOL
    root = entropy(np.sqrt(p))
    assert root <= g(cov.sum(axis=1)).sum() + TOL
    counts["cuts"] += 1
    total = np.zeros(len(a.T))
    level = [(p, a, root, cov)]
    for k in range(len(a.T)):
        children = []
        for parent, bits, s, c in level:
            mask = bits[:, k] == 1
            if mask.all() or not mask.any():
                children.append((parent, bits, s, c))
                continue
            mass = parent.sum()
            chi = s
            average = np.zeros_like(c)
            for pick in (~mask, mask):
                sub = parent[pick]
                w = sub.sum()
                if w == 0:
                    continue
                prob = sub / w
                t = entropy(np.sqrt(prob))
                cc = covariance(prob, bits[pick], b)
                assert np.min(cc) >= -TOL
                children.append((sub, bits[pick], t, cc))
                chi -= w / mass * t
                average += w / mass * cc
            assert -TOL <= chi <= g(c[k].sum()) + TOL
            assert (average[k + 1 :] <= c[k + 1 :] + TOL).all()
            counts["splits"] += 1
            counts["covariance comparisons"] += c[k + 1 :].size
            total[k] += mass * chi
        level = children
    assert abs(total.sum() - root) < TOL
    assert (total <= g(cov.sum(axis=1)) + TOL).all()


def check_law(p, q, n, counts):
    assert abs(p.sum() - 1) < TOL and mtp2(p, q, n)
    for k in range(1, n):
        check_cut(p.reshape(q**k, -1), thresholds(q, k), thresholds(q, n - k), counts)


def random_laws(samples):
    rng = np.random.default_rng(20261125)
    sizes = [(q, n) for q in (2, 3) for n in range(2, (8 if q == 2 else 6))]
    counts = Counter()
    for i in range(samples):
        q, n = sizes[i % len(sizes)]
        x = words(q, n) / (q - 1)
        fields = rng.normal(size=(n, q))
        bonds = np.triu(rng.uniform(0, 1.5, (n, n)), 1)
        logp = fields[np.arange(n), words(q, n)].sum(axis=1) + ((x @ bonds) * x).sum(axis=1)
        p = np.exp(logp - logp.max())
        check_law(p / p.sum(), q, n, counts)
    print(f"Seeded positive laws {samples}, " + ", ".join(f"{n} {k}" for k, n in counts.items()))


def transverse_chain(q, fields, rates):
    """Compare direct diagonalization to time slicing, including vanishing rates."""
    n = len(fields)
    x = words(q, n)
    z = 2 * x / (q - 1) - 1
    energy = -(z @ fields) - 0.7 * (z[:, 1:] * z[:, :-1]).sum(axis=1)
    flip = np.zeros((q**n, q**n))
    for k, rate in enumerate(rates):
        low = x[:, k] < q - 1
        rows = np.flatnonzero(low)
        cols = rows + q ** (n - k - 1)
        levels = x[low, k]
        values = rate * np.sqrt((q - 1 - levels) * (levels + 1))
        flip[rows, cols] = flip[cols, rows] = values
    eig, vec = np.linalg.eigh(np.diag(energy) - flip)
    assert eig[1] - eig[0] > 1e-5
    ground = vec[:, 0]
    assert min(np.linalg.norm(ground - abs(ground)), np.linalg.norm(ground + abs(ground))) < TOL
    # Round off spurious support of size O(machine epsilon) in a disconnected sector.
    p = np.where(abs(ground) < 1e-13, 0, ground**2)
    check_law(p / p.sum(), q, n, Counter())
    beta = 0.7
    exact = (vec**2) @ np.exp(-beta * eig)
    exact /= exact.sum()
    assert mtp2(exact, q, n)
    vals, basis = np.linalg.eigh(flip)
    errors = []
    for steps in (2, 8, 32):
        tau = beta / steps
        kernel = (basis * np.exp(tau * vals)) @ basis.T
        step = np.exp(-tau * energy)[:, None] * kernel
        diag = np.diag(np.linalg.matrix_power(step, steps))
        sliced = diag / diag.sum()
        assert mtp2(sliced, q, n)
        errors.append(np.linalg.norm(sliced - exact, 1))
    assert errors[2] < errors[1] < errors[0]


def fixtures():
    for q in (2, 3):
        pure = np.eye(q) / q
        check_law(pure.ravel(), q, 2, Counter())
        assert abs(entropy(np.sqrt(pure)) - np.log2(q)) < TOL
    transverse_chain(2, [0.2, -0.5, 0.3], [0.8, 1.2, 0.4])
    transverse_chain(2, [0.2, -0.5, 0.3], [0.8, 0, 0.4])
    transverse_chain(3, [0.3, -0.7, 0.2], [0.8, 0.3, 0.4])
    # Strictly positive parity bias has zero two-spin covariances.
    p = (1 + 0.6 * (-1.0) ** words(2, 3).sum(axis=1)) / 8
    assert not mtp2(p, 2, 3)
    p = p.reshape(2, 4)
    assert abs(covariance(p, thresholds(2, 1), thresholds(2, 2))).max() < TOL
    assert entropy(np.sqrt(p)) > 0.4
    # Joint phases can entangle a state with a product Born law.
    phase = np.array([[1, 1], [1, -1]]) / 2
    assert mtp2((phase**2).ravel(), 2, 2) and abs(entropy(phase) - 1) < TOL
    # The ordered q=3 Potts bond fails a two-by-two minor.
    potts = 1 + np.eye(3)
    assert potts[0, 1] * potts[1, 2] < potts[0, 2] * potts[1, 1]
    assert not mtp2((potts / potts.sum()).ravel(), 3, 2)
    print("Passed zero-support, transverse-spin, parity, phase and Potts fixtures")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=10)
    args = parser.parse_args()
    if args.samples < 0:
        parser.error("--samples must be nonnegative")
    if not __debug__:
        parser.error("checks require Python assertions")
    fixtures()
    random_laws(args.samples)
