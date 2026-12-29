"""Independent box-weight checks. Run with plain Python 3 and NumPy."""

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


if __name__ == "__main__":
    check_signed()
    table()
