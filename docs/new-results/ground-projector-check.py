"""Reproducible finite-dimensional checks for ground-projector.tex. Python 3 + NumPy."""
import argparse
import math
import numpy as np


def dag(a):
    return a.T.conj()


def op(a):
    return np.linalg.svd(a, compute_uv=False)[0]


def check_le(x, y, msg, tol=4e-9):
    if x > y + tol * max(1.0, abs(y)):
        raise AssertionError((msg, x, y))


def close(x, y, msg, tol=4e-9):
    if not np.allclose(x, y, atol=tol, rtol=tol):
        raise AssertionError((msg, np.max(np.abs(x - y))))


def realign(z, a, b):
    return z.reshape(a, b, a, b).transpose(0, 2, 1, 3).reshape(a*a, b*b)


def entropy(x):
    x = x[x > 0]
    return -np.dot(x, np.log(x))


def random_matrix(rng, n, m):
    return rng.standard_normal((n, m)) + 1j*rng.standard_normal((n, m))


def random_proj(rng, n, g):
    q, _ = np.linalg.qr(random_matrix(rng, n, g))
    return q @ dag(q)


def marginals(p, a, b):
    z = p.reshape(a, b, a, b)
    return z.trace(axis1=1, axis2=3), z.trace(axis1=0, axis2=2)


def spectrum(z):
    p, u = np.linalg.eigh(z)
    keep = p > 2e-12
    return p[keep], u[:, keep]


def check_projection(p, a, b, rng):
    """Check matrix identity and norm, singular values, MI, and product approximants."""
    g = round(p.trace().real)
    close(p @ p, p, "idempotence")
    close(dag(p), p, "Hermitian")
    rho_a, rho_b = marginals(p / g, a, b)
    x, u = spectrum(rho_a)
    y, v = spectrum(rho_b)
    basis = np.kron(u, v)
    p0 = dag(basis) @ p @ basis
    close(basis @ p0 @ dag(basis), p, "compression")
    a0, b0 = len(x), len(y)
    r = realign(p0, a0, b0)
    weights = np.outer(np.kron(x, x), np.kron(y, y))**0.25
    m = r * weights
    n = r / (g * weights)
    t = r / math.sqrt(g)
    xw = np.kron(x, x)**0.25
    lhs = m @ dag(n)
    rhs = xw[:, None] * (t @ dag(t)) / xw[None, :]
    close(lhs, rhs, "weighted similarity")
    close(op(n), 1.0, "inverse correlation map")
    # Transposed convention of the Lean proof. This product is generally nonnormal.
    yw = np.kron(y, y)**0.25
    right = t.T @ t.conj()
    cyclic = n.T @ m.conj()
    close(cyclic, right * yw[None, :] / yw[:, None], "right cyclic identity")
    # Tracing out A' gives X Y. Its reverse product is exactly the A marginal.
    split = p0.reshape(a0, b0, a0, b0).transpose(0, 1, 3, 2).reshape(-1, a0)
    tripartite = (split @ dag(split) / g).reshape(a0, b0, b0, a0, b0, b0)
    close(dag(split) @ split / g, np.diag(x), "Y X equals the left marginal")
    close(tripartite.trace(axis1=0, axis2=3).reshape(right.shape), right, "trace A")
    close(tripartite.trace(axis1=2, axis2=5).reshape(p0.shape), p0/g, "trace B'")
    u0, schmidt, vh0 = np.linalg.svd(t, full_matrices=False)
    lam = schmidt**2
    s = np.linalg.svd(m, compute_uv=False)
    close(lam.sum(), 1, "unit Hilbert-Schmidt probability")
    check_le(s@s, 1, "weighted contraction")
    for alpha in (0.25, 0.65, 0.9, 1.0, 2.0):
        # Numerical noise in zero singular values is magnified by small powers.
        check_le(sum(lam[lam > 1e-12]**alpha), sum(s**alpha), "moment")
    for j in range(len(s)):
        if lam[j] < 2e-11:
            break
        check_le(sum(np.log(lam[:j+1])), sum(np.log(s[:j+1])), "log majorization")
    mi = entropy(x) + entropy(y) - math.log(g)
    reflected = entropy(lam)
    check_le(0, mi, "MI positivity")
    check_le(mi, reflected, "reflected entropy")
    for alpha in (0.55, 0.7, 0.9):
        check_le(reflected, math.log(sum(s**alpha)) / (1-alpha), "entropy estimate")
    # Theorem 4. Build the two reference states and test the actual operator order.
    z = np.cbrt(lam).sum()
    for rank in range(1, (len(s)+1)//2):
        delta = s[rank]
        check_le(lam[2*rank-1]**2, delta, "doubling rank")
        check_le(lam[2*rank:].sum(), z*np.cbrt(delta), "full Schmidt tail")
    w = np.cbrt(lam)/z
    ua = (u0*w) @ dag(u0)
    vb = (vh0.T*w) @ vh0.conj()
    sigma = ua.reshape(a0,a0,a0,a0).trace(axis1=1,axis2=3)
    tau = vb.reshape(b0,b0,b0,b0).trace(axis1=1,axis2=3)
    close(sigma.trace(), 1, "left reference state")
    close(tau.trace(), 1, "right reference state")
    slack = z**3 * np.kron(sigma,tau) - p0/g
    check_le(0, np.linalg.eigvalsh(slack).min(), "product domination")
    # Arbitrary non-Hermitian product approximant, with possible support leakage.
    l = random_matrix(rng, a, a)
    r0 = random_matrix(rng, b, b)
    k = np.kron(l, r0) / (op(l)*op(r0))
    k0 = dag(basis) @ k @ basis
    err = np.linalg.norm((realign(k0, a0, b0) * weights) - m)
    check_le(np.linalg.norm(s[1:]), err, "rank-one tail")
    check_le(err, op(k-p), "error after weighting")
    approx = n.T @ (realign(k0,a0,b0)*weights).conj()
    check_le(np.linalg.norm(cyclic-approx), err, "whitened column contraction")
    check_le(np.linalg.norm(np.linalg.svd(cyclic,compute_uv=False)[1:]), err,
             "Frobenius tail of nonnormal representative")
    return mi, reflected


def reorder(m, sites, order):
    both = list(order) + [sites + i for i in order]
    return m.reshape([2]*(2*sites)).transpose(both).reshape(m.shape)


def insert(opr, sites, indices):
    rest = [i for i in range(sites) if i not in indices]
    extended = np.kron(opr, np.eye(2**len(rest)))
    return reorder(extended, sites, np.argsort(list(indices) + rest))


def grid_example(rng):
    # A deformed symmetric space on the 2 by 3 grid. Columns are grouped.
    # All edge kernels are invertible local images of the symmetric two-spin space.
    sites = 6
    edges = [(0,1),(2,3),(4,5),(0,2),(1,3),(2,4),(3,5)]
    maps = [np.eye(2)+0.21*random_matrix(rng,2,2) for _ in range(sites)]
    singlet = np.array([0,1,-1,0])
    terms = []
    for i, j in edges:
        forbidden = np.linalg.solve(dag(np.kron(maps[i],maps[j])), singlet)
        forbidden /= np.linalg.norm(forbidden)
        terms.append(insert(np.outer(forbidden,forbidden.conj()), sites, (i,j)))
    vals, vecs = np.linalg.eigh(sum(terms))
    keep = vals < 1e-10
    p = vecs[:,keep] @ dag(vecs[:,keep])
    close(keep.sum(), 7, "grid multiplicity")
    for term in terms:
        close(term @ p, np.zeros_like(p), "frustration free")
    if op(terms[0] @ terms[3] - terms[3] @ terms[0]) < 0.01:
        raise AssertionError("commuting test not discriminating")
    k = np.eye(64)
    for term in terms:
        k = (np.eye(64)-term) @ k
    close(k @ p, p, "fixing the ground space")
    close(p @ k, p, "adjoint fixing the ground space")
    delta = op(k-p)**2
    check_le(delta, 1 - 1e-10, "contraction", 0)
    rank = np.count_nonzero(np.linalg.svd(realign(k, 4, 16), compute_uv=False)>1e-10)
    mi, reflected = check_projection(p, 4, 16, rng)
    return vals[~keep][0], delta, rank, mi, reflected


def rotating_cluster(rng):
    """A small frustrated Hamiltonian whose clipped projector is genuinely different."""
    eye = np.eye(8)
    x = np.array([[0., 1.], [1., 0.]])
    z = np.diag([1., -1.])
    left = insert(np.kron(z, z), 3, (0, 1))
    right = insert(np.kron(x, x), 3, (1, 2))
    close(left @ right, -right @ left, "anticommuting neighbouring terms")
    h = (eye-left)/2 + (eye-right)/2
    p = (eye + (left + right)/math.sqrt(2))/2
    ground = 1 - 1/math.sqrt(2)
    close(np.linalg.eigvalsh(h), np.repeat([ground, 2-ground], 4), "split sectors")
    close(h @ p, ground*p, "frustrated rank-four ground band")
    middle = reorder(p, 3, (1, 0, 2))
    mi, _ = check_projection(middle, 2, 4, rng)
    close(mi, math.log(2), "interior interval")
    # This cutoff is deliberately small to make the rotation visible.
    # It tests the mistake of assuming exact invariance, not the asymptotic scale.
    t = .5
    clipped = t*(eye-left)/2 + (eye-right)/2
    vals, vecs = np.linalg.eigh(clipped)
    q = vecs[:, :4] @ dag(vecs[:, :4])
    close(q, (eye + (t*left + right)/math.sqrt(1+t*t))/2, "clipped band")
    angle = math.sqrt((1-(1+t)/math.sqrt(2*(1+t*t)))/2)
    close(op(q-p), angle, "exact rotation")
    close(op(np.linalg.matrix_power(q, 16)-p), angle, "powers cannot undo rotation")
    check_le(.1, op(q@p-p), "countercheck for exact preservation")
    # With one energy inside each band, the degree-one filter is exact for Q.
    filter_q = (vals[-1]*eye-clipped)/(vals[-1]-vals[0])
    close(filter_q, q, "polynomial targets the clipped band")
    close(op(filter_q-p), angle, "independent error against the original projection")
    for mask in range(8):
        a = [i for i in range(3) if (mask >> i) & 1]
        b = [i for i in range(3) if i not in a]
        edges = sum((i in a) != (i+1 in a) for i in range(2))
        mi, _ = check_projection(reorder(p, 3, a+b), 2**len(a), 2**len(b), rng)
        check_le(mi, math.log(2)*edges, "three-site edge count")
    return angle


def verify_compression(rng):
    """Successive Schmidt projections on the chain of physical-copy pairs."""
    length = 5
    p = random_proj(rng, 2**length, 11)
    psi = (p / math.sqrt(11)).reshape([2]*(2*length))
    pairs = [v for i in range(length) for v in (i, length+i)]
    psi = psi.transpose(pairs).copy().ravel()
    for rank in (1, 3, 4, 8, 16):
        state = psi.copy()
        loss_bound = 0.
        for i in range(1, length):
            s = np.linalg.svd(psi.reshape(4**i, -1), compute_uv=False)
            loss_bound += sum(s[rank:]**2)
            a = state.reshape(4**i, -1)
            u = np.linalg.svd(a, full_matrices=False)[0][:, :rank]
            state = (u @ (dag(u) @ a)).ravel()
        kept = np.vdot(state, state).real
        close(np.vdot(psi, state), kept, "nested full projections")
        check_le(1-kept, loss_bound, "simultaneous tail")
        for i in range(1, length):
            check_le(np.linalg.matrix_rank(state.reshape(4**i, -1), tol=1e-10),
                     rank, "all MPS bonds after final projection")
        x = state.reshape([2]*(2*length)).transpose(np.argsort(pairs))
        x = x.reshape(p.shape)
        rho = x @ dag(x) / kept
        close(rho.trace(), 1., "MPO trace")
        check_le(0., np.linalg.eigvalsh(rho)[0], "MPO positivity")
        check_le(abs(np.linalg.eigvalsh(rho - p/11)).sum(),
                 2*math.sqrt(max(0., 1-kept)) + 1e-10, "full trace distance")
        for i in range(1, length):
            z = realign(rho, 2**i, 2**(length-i))
            check_le(np.linalg.matrix_rank(z, tol=1e-10), rank**2, "all MPO bonds")


def verify_endpoints():
    """Check every possible endpoint near both short/long transitions."""
    count = 0
    for ell in range(1, 11):
        for length in range(8*ell+2):
            for p in range(length+1):
                for r in range(p, length+1):
                    if r-p <= 4*ell:
                        continue
                    a = max(p, ell) - ell
                    b = min(r, length-ell) - ell - 1
                    p0, r0 = a+ell, b+ell+1
                    checks = (0 <= a, a+2*ell <= b, b+2*ell <= length-1,
                              p <= p0 <= r0 <= r, (p0-p)+(r-r0) <= 2*ell)
                    if not all(checks):
                        raise AssertionError(("interval geometry", length, ell, p, r))
                    count += 1
    return count


def verify_scales():
    """Work in logarithms to avoid overflow at the conservative Lean scales."""
    for q in [2, 3, 16]:
        for gap in [1., .1, .01]:
            c = gap/64
            start = 3
            while 44*(math.log(q)+6*math.log(start)) > c*start/64:
                start *= 2
            # Choose D a power of two, keeping only its logarithm.
            log_d = (math.ceil(c*start**4/math.log(2))+1)*math.log(2)
            for j in [1, 2, 3, 49, 1024]:
                k = math.ceil((6*j*log_d/c)**.25)
                log_rank = 44*k**3*(math.log(q)+6*math.log(k))
                log_err = -c*k**4
                check_le(log_rank, 2*j*log_d, "sampled rank")
                check_le(log_err, -6*j*log_d, "sampled error")
                check_le(math.log(4)+6*math.log(k)+log_err, 0., "flat band error")
                log_tail = math.log(288)+11/8-(k**4-gap)/8
                check_le(log_tail, 4*log_err+math.log(gap/1e6), "residual budget")


def run(seed, trials):
    rng = np.random.default_rng(seed)
    ferromagnet = np.diag([1.,0.,0.,1.])
    close(np.array(check_projection(ferromagnet, 2, 2, rng)),
          math.log(2)*np.ones(2), "equality chain")
    print("Equality chain      MI = reflected entropy = log(2)")
    # Singular marginals, unequal ranks, rare Schmidt weight, and a free subsystem.
    v = np.zeros(12)
    v[0], v[5] = np.sqrt([1-1e-8,1e-8])
    check_projection(np.outer(v,v), 3, 4, rng)
    check_projection(np.kron(np.diag([1,1,0]),np.diag([1,1,1,0])), 3, 4, rng)
    for _ in range(trials):
        a,b = map(int,rng.integers(2,8,2))
        g = int(rng.integers(1,a*b+1))
        check_projection(random_proj(rng,a*b,g),a,b,rng)
    print(f"Random projections  {trials} passed, seed {seed}")
    gap,delta,rank,mi,sr = grid_example(rng)
    print(f"2 x 3 FF grid       g=7, gap={gap:.6f}, MI={mi:.6f}, reflected={sr:.6f}")
    print(f"One ordered sweep   D={rank}, Delta={delta:.6f}, D*Delta={rank*delta:.6f}")
    angle = rotating_cluster(rng)
    print(f"Three-site chain    rank=4, ||P-Q||={angle:.6f} even after 16 powers")
    print(f"Interval geometry   {verify_endpoints()} long intervals passed")
    verify_compression(rng)
    print("Compression         5-site rank-11 ground space, five bond limits passed")
    verify_scales()
    print("Geometric schedule  45 thresholds passed in log space")
    print("All checks passed. A finite sample does not establish asymptotic scaling.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=10938)
    parser.add_argument("--trials", type=int, default=128)
    args = parser.parse_args()
    run(args.seed, args.trials)
