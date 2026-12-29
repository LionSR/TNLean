"""Independent finite checks of the PEPS boundary angle and strip estimates.

From the repository root run
    OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-one-boundary.py
Only NumPy is required. Bond contractions do not complex conjugate the tensors.
"""

from math import prod
import numpy as np


def op(a):
    return np.linalg.norm(a, 2)


def basis(a):
    u, s, _ = np.linalg.svd(a, full_matrices=False)
    return u[:, s > 1e-11 * s.max()]


def defect(left, middle, right):
    """Orthonormalize the actual three physical images separately.

    The middle tensor carries indices (physical, left, exposed, right).
    Left and right tensors carry (exposed, physical, left) and
    (exposed, right, physical), respectively.
    """
    p, q = left.shape[1], right.shape[2]
    dim = p * len(middle) * q
    u = basis(np.einsum("ipl,bler,qk->pbqierk", left, middle, np.eye(q),
                        optimize=True).reshape(dim, -1))
    v = basis(np.einsum("bler,jrq,pk->pbqkjle", middle, right, np.eye(p),
                        optimize=True).reshape(dim, -1))
    w = basis(np.einsum("ipl,bler,jrq->pbqije", left, middle, right,
                        optimize=True).reshape(dim, -1))
    assert op(w - u @ (u.conj().T @ w)) < 2e-10
    assert op(w - v @ (v.conj().T @ w)) < 2e-10
    return op(u.conj().T @ v - (u.conj().T @ w) @ (w.conj().T @ v))


def marginals(g, dims):
    l, e, r = dims
    t = g.reshape(l, e, r, l, e, r)
    le = np.einsum("aibcjb->aicj", t).reshape(l*e, l*e)
    er = np.einsum("aibajd->ibjd", t).reshape(e*r, e*r)
    return le, np.einsum("aibajb->ij", t), er


def identity_probe():
    """A genuinely singular Gram matrix with a nonunitary mixing on E."""
    rng = np.random.default_rng(135)
    def rand(*size):
        return rng.standard_normal(size) + 1j * rng.standard_normal(size)

    left, right = rand(3, 4), rand(2, 4)
    # L E1 E2 R with E1 and E2 mixed, plus a kernel on the exposed space.
    f = rand(4, 5)
    i = np.eye(2)
    m = np.kron(left, right) @ np.kron(i, np.kron(f, i))
    g = m.conj().T @ m
    le, e, er = marginals(g, (2, 5, 2))
    assert np.linalg.matrix_rank(g) == 6 and np.linalg.matrix_rank(e) == 4
    recovered = np.kron(le @ np.kron(i, np.linalg.pinv(e)), i) @ np.kron(i, er)
    assert op(g - recovered) < 1e-11 * op(g)
    assert op(np.kron(le, i) @ np.kron(i, er) -
              np.kron(i, er) @ np.kron(le, i)) > 1e-3 * op(g)**2
    ends = i[None, :, :]
    tensor = m.reshape(6, 2, 5, 2)
    delta = defect(ends, tensor, ends)
    assert delta < 1e-11
    for a, c in ((1, 1), (2, 1), (1, 2), (2, 3)):
        angle = defect(rand(a, 4, 2), tensor, rand(c, 2, 5))
        assert angle < 1e-11
    perturbed = tensor + 0.03 * rand(*tensor.shape)
    assert defect(ends, perturbed, ends) > 1e-3
    print(f"singular probe  rank={np.linalg.matrix_rank(g)}  defect={delta:.3g}")

def sharp_probe():
    """Absolute recovery error and amplification by nonidentity attachments."""
    t = 0.6
    for d in (2, 4, 6, 8):
        phi = np.eye(d).flatten() / np.sqrt(d)
        p = np.outer(phi, phi)
        m = np.eye(d*d) + (np.sqrt(1+t)-1) * p
        g = m.T @ m
        le, e, er = marginals(g, (d, 1, d))
        recovered = np.kron(le, er) / e[0, 0]
        middle = m.reshape(d*d, d, 1, d)
        ends = np.eye(d)[None, :, :]
        delta = defect(ends, middle, ends)
        assert abs(delta - t/(d*d+t)) < 1e-12
        a, b = op(le)/d, op(er)/d
        upper = (d*d-1) * np.sqrt(a*b) * delta
        assert abs(op(g - recovered) - upper) < 1e-11
        x, z = np.split(np.eye(d), 2)
        angle = defect(x[:, None, :], middle, z[:, :, None])
        assert abs(angle - t/(2+t)) < 1e-11
        print(f"d={d}  probe={delta:.6f}  absolute error={upper:.6f}  "
              f"other attachments={angle:.6f}")

def ill_conditioned_probe():
    """Even qubit probes have no uniform converse without conditioning."""
    c = 9
    i = np.eye(2)[None, :, :]
    for u in (0.1, 0.01, 0.001, 0.0001):
        weights = [1, u, u, c*u*u]
        middle = np.diag(np.sqrt(weights)).reshape(4, 2, 1, 2)
        probe = defect(i, middle, i)
        target = (c-1)*u/((1+u)*(1+c*u))
        assert abs(probe - target) < 1e-12
        side = np.diag([np.sqrt(np.sqrt(c)*u), 1])[None, :, :]
        other = defect(side, middle, side)
        assert abs(other - 0.5) < 1e-11
        print(f"u={u:.4g}  probe={probe:.6f}  rescaled probe={other:.6f}")

def sharp_and_singular():
    # Three vertices with a common physical dimension 4 and bond dimension 2.
    ends = np.eye(4)[:, :2][None, :, :]
    i, z = np.eye(2), np.diag([1.0, -1.0])
    for t in (0.0, 0.03, 0.4, 0.96):
        g = np.eye(4) + t * np.kron(z, z)
        m, inv = np.sqrt(g), np.linalg.inv(np.sqrt(g))
        err = op(np.eye(4) - (1 - t**2) * inv @ inv)
        angle = defect(ends, m.reshape(4, 2, 1, 2), ends.transpose(0, 2, 1))
        assert abs(err - t) < 1e-12 and abs(angle - t) < 1e-12
        # A hidden two-level exposed leg makes the same middle image singular.
        singular = np.zeros((4, 2, 2, 2))
        singular[:, :, 0, :] = m.reshape(4, 2, 2)
        p, x = np.diag([1.0, 0.0]), np.array([[0.0, 1.0], [0.0, 0.0]])
        a = np.kron(i, p) + np.kron(z, x)
        b = np.kron(p, i) + t * np.kron(x.T, z)
        gram = singular.reshape(4, -1).T @ singular.reshape(4, -1)
        assert op(gram - np.kron(a, i) @ np.kron(i, b)) < 1e-12
        hidden = defect(ends, singular, ends.transpose(0, 2, 1))
        assert abs(hidden - t) < 1e-12
        print(f"t={t:.2f}  relative={err:.6f}  angle={angle:.6f}  "
              f"unsupported product error=0  singular angle={hidden:.6f}")


def exp_h(h):
    eig, u = np.linalg.eigh(h)
    return (u * np.exp(eig)) @ u.conj().T


def place(a, idx, dims):
    order = list(idx) + [j for j in range(len(dims)) if j not in idx]
    perm = np.argsort(np.arange(prod(dims)).reshape(dims).transpose(order).ravel())
    return np.kron(a, np.eye(len(perm) // len(a)))[np.ix_(perm, perm)]


def ring(k, rng):
    """Noncommuting nearest-neighbor Hamiltonian with k qubits on each exposed arc."""
    n = 2 + 2 * k
    # In tensor-product order L, E, R the physical cycle visits R halfway through.
    cycle = [0, *range(1, k+1), n-1, *range(k+1, n-1)]
    dims = [2] * n
    terms = []

    def rand(shape):
        return rng.normal(size=shape) + 1j * rng.normal(size=shape)

    def term(sites, scale):
        a = rand((2**len(sites),) * 2)
        h = a + a.conj().T
        terms.append((set(sites), place(scale * h / op(h), sites, dims)))

    for site, nxt in zip(cycle, cycle[1:] + cycle[:1]):
        term([site], 0.16)
        term([site, nxt], 0.3)

    def local(sites):
        return sum(h for s, h in terms if s <= sites)

    all_sites = set(range(n))
    h, a, b, c = [local(all_sites - s) for s in (set(), {n-1}, {0}, {0, n-1})]
    p, q = local({0}), local({n-1})
    m, inv = exp_h(h), exp_h(-h)
    candidate = exp_h(2 * a) @ exp_h(-2 * c) @ exp_h(2 * b)
    assert op(candidate - candidate.conj().T) > 1e-10
    rel = inv @ candidate @ inv - np.eye(len(h))
    u, v = exp_h(b + p) @ inv, exp_h(-a - q) @ m
    up, vp = exp_h(c + p) @ exp_h(-a), exp_h(-c - q) @ exp_h(b)
    identity = np.linalg.solve(v, np.linalg.solve(up, vp @ u - up @ v))
    assert op(rel - identity) < 2e-10
    # Compare with the exact marginal product, using the same LE, ER order.
    e = 4**k
    g = (m.conj().T @ m).reshape(2, e, 2, 2, e, 2)
    le = np.einsum("ierjfr->iejf", g).reshape(2*e, 2*e)
    er = np.einsum("ierifs->erfs", g).reshape(2*e, 2*e)
    mid = np.einsum("ierifr->ef", g)
    marginal = np.kron(le, np.eye(2)) @ np.kron(np.eye(2),
        np.linalg.solve(np.kron(mid, np.eye(2)), er))
    eps = min(op(rel), op(inv @ marginal @ inv - np.eye(len(h))))
    assert eps < 1
    angles = [defect(rand((2, 3, 2)), m.reshape(2**n, 2, e, 2), rand((2, 2, 4)))
              for _ in range(4)]
    assert max(angles) <= eps + 2e-10
    print(f"ring={n}  relative cut={op(rel):.8f}  best test={eps:.8f}  "
          f"largest angle={max(angles):.8f}")


def strip(t, n=5):
    """Compute the spectrum of the overlapping two-site parent on a path."""
    z = np.diag([1.0, -1.0])
    middle = np.sqrt(np.eye(4) + t * np.kron(z, z)).reshape(4, 2, 2)
    sites = [np.eye(2).reshape(2, 1, 2)] + [middle] * (n-2) + [np.eye(2).reshape(2, 2, 1)]
    dims = [len(s) for s in sites]
    h = np.zeros((prod(dims),) * 2)
    for j, (first, second) in enumerate(zip(sites, sites[1:])):
        joined = np.einsum("pil,qlr->pqir", first, second)
        u = basis(joined.reshape(len(first)*len(second), -1))
        h += place(np.eye(len(u)) - u @ u.T, [j, j+1], dims)
    eig = np.linalg.eigvalsh(h)
    assert abs(eig[0]) < 1e-10 and eig[1] >= 1-2*t-1e-10
    print(f"path={n}  t={t:.2f}  1-2t={1-2*t:.6f}  gap={eig[1]:.6f}")


def long_tail(n, omega, alpha):
    """An exponentially small mixing of one high mode into two low modes."""
    # Bits are ordered L, E, R. On-site fields favor h=(1,0...,0).
    dim = 2**n
    h = dim//2
    u, v = dim//2 - 2, dim - 1
    w = np.zeros(dim)
    w[u] = w[v] = 2**-0.5
    high = np.eye(dim)[h]
    s = np.exp(-alpha*n)
    c = np.sqrt(1-s*s)
    rotation = np.eye(dim) + (c-1)*(np.outer(high, high) + np.outer(w, w))
    rotation += s*(np.outer(w, high) - np.outer(high, w))
    energies = omega * np.array([n - 2*(i ^ h).bit_count() for i in range(dim)])
    m = np.diag(np.exp(energies)) @ rotation.T
    perturbation = (rotation * energies) @ rotation.T - np.diag(energies)
    assert abs(op(perturbation) - 2*omega*(n-1)*s) < 2e-11
    ends = np.eye(2)[None, :, :]
    middle = m.reshape(dim, 2, 2**(n-2), 2)
    # The two witnesses are exactly orthogonal to every column imposing both tensors.
    x = np.einsum("pl,bl,q->pbq", np.eye(2), middle[:, :, -1, 0], np.eye(2)[1])
    y = np.einsum("p,br,rq->pbq", np.eye(2)[0], middle[:, 1, -1, :], np.eye(2))
    assert np.linalg.norm(np.einsum("pbq,bpeq->e", x, middle)) < 1e-10
    assert np.linalg.norm(np.einsum("pbq,bpeq->e", y, middle)) < 1e-10
    measured = np.vdot(x, y)/(np.linalg.norm(x)*np.linalg.norm(y))
    lower = witness(n, omega, alpha)
    assert abs(measured - lower) < 1e-10
    angle = defect(ends, middle, ends)
    assert angle >= lower - 2e-9
    print(f"tail={n}  norm={op(perturbation):.6g}  witness={lower:.7f}  angle={angle:.7f}")


def witness(n, omega, alpha):
    amplification = np.exp((4*omega-2*alpha)*n-4*omega) - np.exp(-2*alpha*n)
    return amplification/(amplification + 2*(1+np.exp(4*omega)))


if __name__ == "__main__":
    identity_probe()
    sharp_probe()
    ill_conditioned_probe()
    sharp_and_singular()
    gen = np.random.default_rng(831)
    for length in (1, 2):
        ring(length, gen)
    for coupling in (0.0, 0.1, 0.35, 0.49):
        strip(coupling)
    for size in (4, 6, 8):
        long_tail(size, 0.8, 0.75)
