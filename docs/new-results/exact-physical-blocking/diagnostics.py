"""Small adversarial tests of the strip proof. Run python diagnostics.py."""
import os
for t in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[t] = "1"
from functools import reduce
from itertools import product
import json
import numpy as np

def kron(*args):
    return reduce(np.kron, args)

def on(a, i, n):
    return kron(np.eye(2**i), a, np.eye(2**(n-i-1)))

def projector(x):
    u, s, _ = np.linalg.svd(x, full_matrices=False)
    v = u[:, s > 1e-10]
    return v @ v.conj().T

def close(x, y, tol=1e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)

def comm(a, b):
    return float(np.linalg.norm(a @ b - b @ a))

def column_gram(n, amp, perturb):
    # Explicit sum over all vertical Bell indices in the diagonal example.
    bits = np.array(list(product([1, -1], repeat=n)), dtype=float)
    mat = np.zeros((2**n, 2**n))
    for up in bits:
        z = bits[:, None, :] * bits[None, :, :]
        mat += np.prod(1 + amp * z * up + perturb * z, axis=-1)
    return mat / 2**n

def check_gram():
    m = column_gram(4, .75, 0)
    close(m, np.ones_like(m))
    bad = column_gram(4, .75, .1)
    s = np.linalg.svd(bad, compute_uv=False)
    assert s[1] > .1
    return {"factorized_rank": int(np.linalg.matrix_rank(m)),
            "perturbed_rank": int(np.linalg.matrix_rank(bad))}

def check_cover():
    # Two overlapping triples. Adjacent Z checks agree on their shared spin.
    n = 5
    z = [on(np.diag([1.,-1.]), i, n) for i in range(n)]
    eye = np.eye(2**n)
    e = [(eye + z[i] @ z[i+1])/2 for i in range(n-1)]
    p, q = e[0] @ e[1], e[2] @ e[3]
    f = np.array([[1., .42j],[.11j, 1.2]])
    left, right, shared = (on(f, i, n) for i in [1,3,2])
    lp, rq = projector(left @ p), projector(right @ q)
    close(comm(lp, rq), 0)
    expected = projector(left @ right @ p @ q)
    close(lp @ rq, expected)
    # Dropping the separated-centers hypothesis can destroy commutation.
    overlap = comm(projector(shared @ p), projector(shared @ q))
    assert overlap > .1
    return {"disjoint_centers_error": comm(lp, rq),
            "shared_filter_commutator": overlap}

def check_buffer():
    # Three enlarged kernels W_i sit inside commuting support spaces V_i.
    # Their intersection is the line e0 in both cases.
    e = np.eye(5)
    v = [projector(e[:, ids]) for ids in ((0,1,2), (0,2,3), (0,1,4))]
    w = [projector(np.stack([e[0],x],axis=1))
         for x in (e[1]+e[2],e[2]+e[3],e[4])]
    for a,b in zip(w,v):
        close(b@a, a)
    close(v[0] @ v[1] @ v[2],np.diag([1,0,0,0,0]))
    assert comm(w[0],w[1]) > .1
    h = sum(e-a for a in w)
    close(h@e[0],0)
    assert np.linalg.eigvalsh(h)[1] >= 1-1.e-10
    # Without intersection equality two nearly parallel lines can have
    # very small gap, even if both comparison supports are the whole space.
    x = np.array([1.,1.e-4])
    a = np.diag([1.,0.])
    b = np.outer(x,x)/(x@x)
    bad = np.linalg.eigvalsh(2*np.eye(2)-a-b)[0]
    assert 0 < bad < 1.e-7
    return {"enlarged_kernel_commutator":comm(w[0],w[1]),
            "gap_without_intersection_equality":float(bad)}

def check_ring(n):
    z = np.diag([1.,-1.])
    f = np.array([[1., .25 + .15j], [.25 - .15j, .95]])
    t = f @ z @ np.linalg.inv(f)
    eye = np.eye(2**n)
    a = [on(t, i, n) for i in range(n)]
    cor = [(eye + a[i] @ a[(i+1)%n])/2 for i in range(n)]
    for i, b in enumerate(cor):
        close(b @ b, b)
        close(comm(b, cor[(i+1)%n]), 0)
        close(comm(b, cor[(i+2)%n].conj().T), 0)
    assert comm(cor[0], cor[1].conj().T) > .1
    h = sum((eye-b).conj().T @ (eye-b) for b in cor)
    vals, vecs = np.linalg.eigh(h)
    close(vals[:2], 0)
    assert vals[2] > 1e-6
    g = kron(*([f]*n))[:, [0,-1]]
    close(vecs[:, :2] @ vecs[:, :2].conj().T, projector(g))
    # Verify a local loss estimate before the final (very loose) constant.
    rng = np.random.default_rng(42 + n)
    x = rng.normal(size=2**n) + 1j*rng.normal(size=2**n)
    k = max(np.linalg.norm(e, 2) for e in cor)
    p = eye.copy()
    losses = [0.]
    for e in cor[:-1]:
        p = p @ e
        losses.append(np.linalg.norm(x-projector(p) @ x)**2)
    b = [np.linalg.norm(x-e @ x)**2 for e in cor[:-1]]
    for i in range(n-1):
        for j in range(i+1, n):
            rhs = 2*(1+k)**2*(losses[i+1]-losses[i])
            rhs += (2*k**2)**(j-i)*sum(b[i+1:j])
            assert losses[j]-losses[i] <= rhs + 1e-9
    return {"sites": n, "kernel_dimension": 2, "first_excitation": float(vals[2])}

def check_cuts():
    # Coordinates are A, B, C, D, E, AB, BC, ABC. Three purity
    # identities, assuming opposite regions in those partitions factor.
    eq = np.array([[1,-1, 1,0, 0,0, 0,-1],
                   [1, 0, 0,1,-1,0,-1, 0],
                   [0, 0,-1,1,-1,1, 0, 0]])
    cmi = np.array([0,-1,0,0,0,1,1,-1])
    assert np.array_equal(eq[0] - eq[1] + eq[2], cmi)
    # A mixed code with two perfectly readable sectors. In each sector
    # a ring of pure bonds has cut entropy equal to its two outer weights.
    for left, middle, right in product(range(1,4), repeat=3):
        ent = lambda a, b: 1 + .5 * sum(w[a] + w[b] for w in
                  ([1,2,3,4,5], [5,3,2,1,4]))
        l, m, r = left, left+middle, left+middle+right
        if r >= 5:
            continue
        assert ent(0,m)+ent(l,r) == ent(l,m)+ent(0,r)
    # Only FOUR pieces. This pure four-qutrit state has EVERY two-body
    # marginal maximally mixed, but nonzero conditional mutual information.
    v = np.zeros((3,)*4)
    for i, j in product(range(3), repeat=2):
        v[i,j,(i+j)%3,(i+2*j)%3] = 1/3
    def entropy(parts):
        rest = [k for k in range(4) if k not in parts]
        mat = v.transpose(parts+rest).reshape(3**len(parts),-1)
        if len(parts)==2:
            close(mat @ mat.T, np.eye(9)/9)
        p = np.linalg.svd(mat, compute_uv=False)**2
        return float(-p[p>0] @ np.log(p[p>0]) / np.log(3))
    for a in range(4):
        for b in range(a+1, 4):
            close(entropy([a,b]), 2)
    bad = entropy([0,1])+entropy([1,2])-entropy([1])-entropy([0,1,2])
    close(bad, 2)
    return {"five_cut_linear_identity": True, "four_piece_CMI_log3_units": bad}

def check_twist():
    # A shift across the seam followed by two local charge-preserving
    # gates, one crossing that seam. The infinitesimal generator must
    # be reconstructed from local commutators up to an overall phase.
    n = 6
    eye = np.eye(2**n)
    occ = [on(np.diag([0.,1.]), i, n) for i in range(n)]
    def perm(order):
        return eye.reshape([2]*n+[2**n]).transpose(order+[n]).reshape(eye.shape)
    def gate(a,b,t):
        order = list(range(n))
        order[a],order[b] = b,a
        return np.cos(t)*eye + 1j*np.sin(t)*perm(order)
    s = perm([5,0,1,2,3,4])
    v, b = gate(0,1,.43), gate(5,0,.68)
    def twist(t):
        g = np.diag(np.exp(1j*t*np.diag(occ[0])))
        return g @ b @ g.conj().T @ v @ g @ s
    def forget(x,i):
        # Conditional expectation from an orthonormal Pauli basis.
        xx = on(np.array([[0,1],[1,0.]]),i,n)
        zz = eye-2*occ[i]
        x = (x + xx@x@xx)/2
        return (x + zz@x@zz)/2
    t, h = .531, 1.e-5
    u = twist(t)
    k = (twist(t+h)-twist(t-h))/(2*h) @ u.conj().T
    k -= eye*np.trace(k)/len(eye)
    # The patch wraps from site 4 to site 1. Its nonzero output
    # primitive is at 0,1. The input primitive need only include 0.
    d = 1j*(occ[0]+occ[1]-u@occ[0]@u.conj().T)
    recovered = 0j*eye
    seen = []
    for i in [3,0,5,2,1,4]:
        term = d-forget(d,i) if i in (0,1,5) else 0j*eye
        close(k-forget(k,i), term, tol=1e-8)
        for j in seen:
            term = forget(term,j)
        recovered += term
        seen.append(i)
    close(k,recovered,tol=1e-8)
    return {"traceless_generator_error":float(np.linalg.norm(k-recovered))}

if __name__ == "__main__":
    print(json.dumps({"column": check_gram(), "cover": check_cover(),
                      "buffer": check_buffer(), "cuts": check_cuts(), "twist": check_twist(),
                      "rings": [check_ring(n) for n in (4,5,6,7,8)]},
                     indent=2, sort_keys=True))
