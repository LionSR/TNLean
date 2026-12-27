"""Dense checks for docs/new-results/weakly-filtered-wires.md.

Run with Python 3 and NumPy. The two outer cells each have dimension 2
and the central cell has dimension 4. A single split sweep has a small
but nonzero remainder. This tests the finite pin estimate directly.
"""

from itertools import product
from math import exp, log, prod

import numpy as np


def kron(*args):
    result = np.array(1.0)
    for x in args:
        result = np.kron(result, x)
    return result


def unit(i, j):
    return np.outer(np.eye(2)[i], np.eye(2)[j])


def wire(p, r):
    # Local order [a] [a', b'] [b]. The centre is weakly filtered.
    psi = np.zeros(16, dtype=complex)
    for i, j in product(range(2), repeat=2):
        prob = (p, 1 - p)[i] * (r, 1 - r)[j]
        psi[12 * i + 3 * j] = prob**0.5 * (1 + 2e-6 * (-1) ** (i + j))
    psi /= np.linalg.norm(psi)
    left, right = psi.reshape(2, 8), psi.reshape(8, 2)

    def projection(cols):
        q, _ = np.linalg.qr(cols)
        return q @ q.conj().T

    # These are the two bond kernel projections, in sweep order.
    x = kron(np.eye(2), projection(left.T))
    y = kron(projection(right), np.eye(2))
    vacuum = np.outer(psi, psi.conj())
    err = x @ y - vacuum
    spectrum = np.linalg.eigvalsh(2 * np.eye(16) - x - y)
    assert abs(spectrum[0]) < 1e-12 and spectrum[1] > 0.99
    assert 1e-7 < np.linalg.norm(err, 2) < DELTA**2 / 2

    # The far projection is the full Schmidt mate on the complementary ray.
    pins = [(np.eye(16), np.eye(16), 1.0, psi)]
    for i, j in product(range(2), repeat=2):
        lower = kron(unit(i, i), projection(left[i, :, None]))
        upper = kron(projection(right[:, j, None]), unit(j, j))
        prob = np.vdot(left[i], left[i]).real * np.vdot(right[:, j], right[:, j]).real
        sector = kron(unit(i, i), np.eye(4), unit(j, j)) @ psi
        pins.append((lower, upper, prob, sector))
    np.testing.assert_allclose(sum(s[3] for s in pins[1:]), psi, atol=1e-13)
    return psi, vacuum, err / DELTA, pins


DELTA = 0.005
# One alternative per gate. The first and second gates do not commute.
GATES = [
    (0.002 + 0.001j, {0: unit(0, 0), 4: unit(0, 0)}),
    (-0.002j, {0: unit(1, 0), 1: unit(1, 0), 4: unit(0, 0)}),
    (-0.001 + 0.002j, {3: unit(1, 1), 7: unit(1, 1)}),
]
GRAM = [(c.conjugate(), {k: a.conj().T for k, a in f.items()})
        for c, f in reversed(GATES)] + GATES


def physical_action(v):
    for c, factors in reversed(GATES):
        v = v + c * (kron(*(factors.get(k, np.eye(2)) for k in range(8))) @ v)
    return v


def coefficients(v):
    return v.reshape([2] * 8).transpose(1, 2, 5, 6, 0, 3, 4, 7).reshape(16, 16)


def word(column, data, chosen, defects):
    psi, vac, err, pins = data
    ops = []
    for cell, sites in enumerate(((0,), (1, 2), (3,))):
        indices = [4 * column + k for k in sites]
        touched = [f for f in chosen if any(k in f for k in indices)]
        if defects[cell] and touched:
            return np.zeros(len(pins))
        if not touched:
            ops.append((err if cell == 1 else np.zeros_like(vac)) if defects[cell] else vac)
            continue
        op = np.eye(16)
        for f in touched:
            op = op @ kron(*(f[k] if k in indices and k in f else np.eye(2)
                             for k in range(4 * column, 4 * column + 4)))
        ops.append(op)
    a, b, c = ops
    return np.array([psi.conj() @ a @ lo @ b @ hi @ c @ psi for lo, hi, _, _ in pins])


def check_pins():
    wires = [wire(0.94, 0.9), wire(0.87, 0.77)]
    prices = np.outer(*[[p**0.25 for _, _, p, _ in data[3]] for data in wires])
    activities = [c for c, _ in GRAM] + [DELTA] * 6
    mass = sum(map(abs, activities))
    assert mass < 1 / 16  # valid even for the complete event neighbourhood
    weights = np.zeros((2,) * len(activities) + prices.shape, complex)
    largest_defect = 0
    for bits in np.ndindex(weights.shape[:-2]):
        chosen = [f for (_, f), a in zip(GRAM, bits) if a]
        values = np.outer(*(word(j, d, chosen, bits[6 + 3*j:9 + 3*j])
                            for j, d in enumerate(wires)))
        assert np.all(np.abs(values) <= prices + 2e-12)
        if any(bits[6:]):
            largest_defect = max(largest_defect, np.abs(values).max())
        weights[bits] = prod(a for a, b in zip(activities, bits) if b) * values
    assert largest_defect > 1e-8
    # Subset zeta transform. Every subvolume retains its own complex denominator.
    for i in range(len(activities)):
        weights = weights.cumsum(axis=i)
    z = weights[..., 0, 0]
    assert np.abs(z).min() > 0.9 and np.abs(z.imag).max() > 1e-5
    for i in range(len(activities)):
        assert np.max(abs(z.take(0, axis=i) / z.take(1, axis=i))) <= 2
    assert np.all(np.abs(weights) <= np.abs(z)[..., None, None] * prices * exp(8 * mass)
                  + 1e-12)
    full = weights[(1,) * len(activities)]
    direct = np.empty_like(full)
    trace_sum = 0
    coherent = np.zeros(256, complex)
    for i, j in np.ndindex(full.shape):
        vec = physical_action(kron(wires[0][3][i][3], wires[1][3][j][3]))
        direct[i, j] = np.vdot(vec, vec)
        if i and j:
            coherent += vec
            trace_sum += np.linalg.norm(coefficients(vec), "nuc")
    residual = np.max(np.abs(full - direct))
    assert residual < 1e-12
    np.testing.assert_allclose(coherent, physical_action(kron(*(w[0] for w in wires))),
                               atol=1e-12)
    norm = np.linalg.norm(coherent)
    assert np.all(np.sqrt(direct.real) / norm <= np.sqrt(prices) * exp(4 * mass) + 1e-12)
    trace = np.linalg.norm(coefficients(coherent), "nuc")
    assert trace <= trace_sum + 1e-12
    # The one crossing gate is identity plus a simple tensor.
    bound = 2**0.5 * np.sqrt(prices[1:, 1:]).sum() * exp(4 * mass)
    assert trace_sum / norm <= bound
    print(f"{z.size} subvolumes, {prices.size} pin choices, max Gram residual {residual:.3g}")
    print(f"largest rescaled defect contribution {largest_defect:.3g}, "
          f"S_1/2 {2 * log(trace / norm):.6g}, bound {2 * log(bound):.6g}")


def area(word):
    stack = []
    total = 0
    for a in word:
        total += len(stack)
        if a > 0:
            stack.append(a)
        elif a < 0 and (not stack or stack.pop() != -a):
            return None
    return total if not stack else None


def check_words():
    balanced = sum(area(w) is not None for w in product(range(-2, 3), repeat=8))
    assert balanced == 1961
    choices = list(product((1, 2), repeat=2))
    small = np.array([[area((0, 0) + u + tuple(-x for x in reversed(v))) == 4
                       for v in choices] for u in choices])
    minor = kron(*([small] * 4))
    assert np.array_equal(minor, np.eye(256))
    print(f"{balanced} balanced words of length eight, R=2 minor size {len(minor)}")


if __name__ == "__main__":
    check_pins()
    check_words()
