"""Independent box-weight checks. Run with Python 3, NumPy and SciPy."""

from itertools import product
from math import sqrt

import numpy as np


def counts(d, n):
    """Count steps explicitly in segments toward a nearest zero face."""
    load = np.zeros((d,) + (n,) * d, dtype=np.int64)
    total = 0
    for x in product(range(n), repeat=d):
        i = min(range(d), key=lambda j: min(x[j], n-x[j]))
        start, stop = (0, x[i]) if x[i] <= n-x[i] else (x[i], n)
        total += (stop-start)**2
        for k in range(start, stop):
            load[(i, *x[:i], k, *x[i+1:])] += 1
    assert int((load**2).sum()) <= total
    assert total == moment(d, n)


def moment(d, n):
    value = sum((2*k+1) * max(0, n-2*k-1)**d for k in range(n))
    assert 2*(d+1)*(d+2)*value <= (n+3)**(d+2)
    return value


def check(w):
    """Each row is an orientation with an arbitrary vector of weight channels."""
    d, _, n, *_ = w.shape
    ell = n-1
    for i in range(d):
        assert not w[i].take(0, axis=i+1).any()
    q = np.array([np.sum(a*a) for a in w])
    a = np.array([np.sum(f*np.roll(f, -1, axis=i+1)) for i, f in enumerate(w)])
    c = w.reshape(d, -1) @ w.reshape(d, -1).T
    b = max(np.max(q-a), np.max((q[:, None] + q[None, :])/2-c))
    coeff = (w.reshape(d, w.shape[1], -1).sum(axis=2)**2).sum(axis=1)/(ell*n**(d-1))
    right = (sqrt(moment(d, n)) + sqrt(n**d))**2 * 2*d*b
    assert np.max(coeff)*ell*n**(d-1) <= right + 1e-8
    if n >= 6*(d+2):
        assert (d+1)*(d+2)*np.max(coeff) <= d*(ell+6*(d+2))**2*b + 1e-8
    return b/np.max(coeff)


def check_signed():
    rng = np.random.default_rng(63)
    for d, n in ((2, 31), (3, 32), (4, 5), (5, 4)):
        counts(d, n)
        w = rng.standard_normal((d, 3) + (n,)*d)
        for i in range(d):
            w[i].swapaxes(0, i+1)[0] = 0
        check(w)


def table():
    print("D  prior product lower  joint lower  finite lower at ell=1000")
    ell = 1000
    for d in range(2, 11):
        n = ell+1
        t = (sqrt(moment(d, n)/n**d)+1)**2
        exact = ell**3/(n * 2*d*t)
        closed = (d+1)*(d+2)/d
        assert exact >= closed * (ell/(ell+6*(d+2)))**2
        old = (d+1)**(d+1)/(2*d**d)
        print(f"{d:2d} {old:16.6f} {closed:13.6f} {exact:17.6f}")


def poisson(d, n):
    """Solve L u = 1 with the orthonormal sine transform on (1,...,n)^D."""
    from scipy.fft import dstn
    shape = (n,)*d
    eigen = 4*np.sin(np.pi*np.arange(1, n+1)/(2*(n+1)))**2
    denom = np.zeros(shape)
    for i in range(d):
        denom += eigen.reshape((1,)*i + (-1,) + (1,)*(d-i-1))
    c = dstn(np.ones(shape), type=1, norm="ortho")
    u = dstn(c/denom, type=1, norm="ortho")
    assert abs(u.sum() - np.sum(c**2/denom)) < 2e-11*u.sum()
    parts = []
    for i in range(d):
        padded = np.pad(u, [(0, 0)]*i + [(1, 1)] + [(0, 0)]*(d-i-1))
        parts.append(-np.diff(padded, n=2, axis=i))
    assert np.min(parts) > -2e-8 and np.max(np.abs(sum(parts)-1)) < 2e-8
    return u


def torsion_bound(d, ell):
    n = ell+1
    rigidity = poisson(d, n).sum()
    return ell**3 * n**(d-1)/(2*d*(sqrt(rigidity) + sqrt(n**d))**2)


def continuum(d):
    """Numerical heat integral with s = D sqrt(t)."""
    from scipy.integrate import quad
    odds = np.arange(1, 128, 2)
    p = (np.pi*odds)**2

    def integrand(s):
        r = s/d
        h = 1-4*r/sqrt(np.pi) if r <= 0.05 else np.sum(8*np.exp(-p*r*r)/p)
        return 2*s * h**d
    x = min(0.05*d, 24)
    area = quad(integrand, 0, x, epsabs=1e-13)[0]
    area += quad(integrand, x, min(2*d, 24), epsabs=1e-13)[0]
    return d/(2*area)


def trial(d, ell, full_check=False):
    """Positive, jointly dependent weights with reflection and coordinate symmetry."""
    n = ell+1
    # Sample the torsion function at the actual bond centers.
    f = np.pad(poisson(d, 2*ell-1), 1) / (2*ell)**2
    sample = f[(slice(1, None, 2),) + (slice(0, None, 2),)*(d-1)]
    base = sample + 0.01/ell**2
    r = (np.arange(ell)+0.5)/ell
    slab = (abs(r-0.5) <= 0.24).astype(float)
    correction = base.mean() * slab.reshape((ell,) + (1,)*(d-1))/ell

    def coefficients(t):
        w = base + t*correction
        k0 = np.sum(w*w)
        k1 = np.sum(w[1:]*w[:-1])
        k2 = np.sum(w[:, 1:]*w[:, :-1])
        k3 = np.sum(w[:, 1:]*w[:, 1:].swapaxes(0, 1))
        k4 = np.sum(w)**2/(ell*n**(d-1))
        return k0, k1, k2, k3, k4

    def residual(t):
        _, k1, k2, k3, _ = coefficients(t)
        return k3-max(k1, k2)
    assert residual(0) > 0
    a, b = 0, 1
    while residual(b) > 0:
        b *= 2
        assert b < 1e4
    for _ in range(48):
        t = (a+b)/2
        if residual(t) >= 0:
            a = t
        else:
            b = t
    k0, k1, k2, k3, k4 = coefficients(a)
    assert k3 >= max(k1, k2)
    w = base + a*correction
    assert np.all(w > 0)
    for j in range(d):
        row = w.swapaxes(j, 0)
        assert np.allclose(row, row[::-1])
        assert np.min(np.diff(row[:(len(row)+1)//2], axis=0)) >= -1e-12
    if full_check:
        from scipy.signal import correlate
        w = np.pad(w, [(1, 0)] + [(0, 0)]*(d-1))
        z = w.swapaxes(0, 1)
        same = correlate(w, w, mode="full")
        same[(ell,)*d] = 0
        assert np.max(same) <= k3 + 1e-9*k0
        cross = correlate(w, z, mode="full")
        assert abs(np.max(cross) - k3) <= 1e-9*k0
        assert np.sum(np.isclose(cross, k3, rtol=1e-10, atol=1e-12)) >= 4
    return a, ell**2*(k0 + k3 - 2*k1)/k4


def torsion_table():
    for d in (2, 3, 4, 8, 32, 128, 512):
        value = continuum(d)
        print(f"D={d}  continuum={value:.8f}  continuum/D={value/d:.8f}")
    for d, ell in ((2, 10), (2, 24), (2, 100), (2, 250), (3, 12), (3, 20), (4, 12)):
        t, upper = trial(d, ell, ell <= 24)
        lower = torsion_bound(d, ell)
        assert lower < upper
        print(f"D={d} ell={ell}  lower={lower:.7f} trial={upper:.7f} t={t:.4f}")

if __name__ == "__main__":
    check_signed()
    table()
    torsion_table()
