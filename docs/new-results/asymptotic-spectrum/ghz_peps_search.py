"""Search for translation-invariant PEPS of small bond dimension for GHZ_r on square tori.

Question (Problem 1 of the note): is there one tensor A[p, l, r, u, d] with bond dimension
D < r whose PEPS on every large torus is proportional to GHZ_r?  The script minimizes the
infidelity  1 - |<GHZ|psi>|^2 / (r <psi|psi>)  summed over a list of tori, by L-BFGS from
random starts.  A minimum near 0 is a candidate; a minimum bounded away from 0 on all starts
is numerical evidence (not a proof) that no such tensor exists for those sizes.

usage: python3 ghz_peps_search.py D r "3x3,3x4,4x4" starts seed [out_path]
"""
from pathlib import Path
import sys
import autograd.numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize

def column(B, Ly):
    """Transfer matrix of a column of Ly sites (periodic) from B[l, r, u, d]."""
    chi = B.shape[0]
    # T[u0, l..., r..., d_last] built site by site, then trace u0 = d_last
    T = np.transpose(B, (2, 0, 1, 3))                 # u, l, r, d
    T = np.reshape(T, (chi, chi, chi, chi))
    for _ in range(Ly - 1):
        # contract d of T with u of next site
        T = np.einsum('uLRd,lrde->uLlRre', T, B)
        s = T.shape
        T = np.reshape(T, (s[0], s[1] * s[2], s[3] * s[4], s[5]))
    return np.einsum('uLRv,uv->LR', T, np.eye(chi))

def trace_power(T, n):
    M = T
    for _ in range(n - 1):
        M = np.dot(M, T)
    return np.trace(M)

def infidelity(x, D, r, tori):
    n = r * D ** 4
    A = np.reshape(x[:n] + 1j * x[n:], (r, D, D, D, D))
    # double layer: B[(l l'), (r r'), (u u'), (d d')]
    B = np.einsum('plrud,pLRUD->lLrRuUdD', A, np.conj(A))
    B = np.reshape(B, (D * D,) * 4)
    tot = 0.0
    for (Lx, Ly) in tori:
        norm = np.real(trace_power(column(B, Ly), Lx))
        ov = 0.0
        for k in range(r):
            ov = ov + trace_power(column(A[k], Ly), Lx)
        tot = tot + 1.0 - np.real(ov * np.conj(ov)) / (r * norm)
    return tot

if __name__ == "__main__":
    D, r = int(sys.argv[1]), int(sys.argv[2])
    tori = [tuple(int(t) for t in s.split('x')) for s in sys.argv[3].split(',')]
    starts, seed = int(sys.argv[4]), int(sys.argv[5])
    out_path = Path(sys.argv[6]) if len(sys.argv) > 6 else Path(f"ghz_D{D}_r{r}.npy")
    rng = np.random.RandomState(seed)
    f = value_and_grad(lambda x: infidelity(x, D, r, tori))
    best = None
    for s in range(starts):
        x0 = rng.randn(2 * r * D ** 4)
        res = minimize(f, x0, jac=True, method='L-BFGS-B', options={'maxiter': 3000})
        print(f"start {s}: loss {res.fun:.3e}", flush=True)
        if best is None or res.fun < best.fun:
            best = res
    if best is not None:
        print(f"D={D} r={r} tori={tori}: best loss {best.fun:.6e}")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        np.save(out_path, best.x)
