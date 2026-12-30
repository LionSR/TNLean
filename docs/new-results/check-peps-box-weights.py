"""Finite certificates need only Python 3. The numerical tests use NumPy and SciPy."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import cosh, sqrt, tanh
import sys

if __name__ != "__main__" or sys.argv[1:] != ["--exact"]:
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


def endpoint_test(d, m):
    """All displacements for a sum of squares. The last axis can be any transverse one."""
    from scipy.signal import correlate
    u = poisson(d, m)
    v = np.pad(u, 1)
    shifted = np.roll(v, 1, axis=0)
    difference = 2*v - shifted - np.roll(v, -1, axis=0)
    excess = (difference * difference.swapaxes(0, 1)).sum()/16
    assert -1e-8 < excess <= m**d/(16*d*d) + 1e-8
    mean, aux = (v+shifted)/2, (v-shifted)/2
    assert np.isclose(mean.sum(), u.sum()) and np.isclose(aux.sum(), 0, atol=1e-7)
    same = correlate(mean, mean) + correlate(aux, aux)
    corner = correlate(mean, mean.swapaxes(0, 1))
    origin = (m+1,)*d
    q = (u*u).sum()
    loss = u.sum()/(2*d)
    v1 = q-loss
    assert np.isclose(same[origin], q)
    same[origin] = 0
    assert np.isclose(same.max(), v1, atol=1e-7)
    for a, b in product(range(2), repeat=2):
        index = (m+1+a, m+1-b)+origin[2:]
        assert np.isclose(corner[index], v1+excess)
        corner[index] = 0
    assert corner.max() <= v1+1e-8*q
    return (loss+excess)*(m+1)**3*(m+2)**(d-1)/u.sum()**2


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


def product_optimum(d):
    """Check the dual expression against the original Helmholtz trial."""
    from scipy.optimize import brentq
    def equation(a):
        return (d+2)*(a-tanh(a))-d*a*tanh(a)**2
    a = brentq(equation, 0.25, d+2)
    mean = 1-tanh(a)/a
    square = 1-1.5*tanh(a)/a+0.5/cosh(a)**2
    energy = 2*a*tanh(a)-2*a*a/cosh(a)**2
    direct = (energy/(2*square))*(square/mean**2)**d
    dual = 2*a**2/(d-1)*((d-1)/(d*mean))**d
    assert abs(dual-direct) <= 1e-10*direct
    return a, dual


def check_mass():
    for ell in (2, 5, 8, 20, 100):
        n = ell+1
        c = np.arange(n)*np.arange(n, 0, -1)
        c = c/np.sqrt(np.mean(c**2))
        b = 1-np.mean(c*np.roll(c, 1))
        for d in (2, 3, 4, 8):
            x = np.arcsinh(sqrt((d-1)*b/2))
            u = 1-np.cosh((2*np.arange(n)-n)*x)/cosh(n*x)
            m = 2*(d-1)*b
            lap = (2+m)*u-np.roll(u, 1)-np.roll(u, -1)
            assert abs(u[0]) < 1e-10 and np.allclose(lap[1:], m)
            assert abs(u.mean()-(1-tanh(n*x)/(n*tanh(x)))) < 1e-10
            assert (d-1)*c.mean()**2 <= d*u.mean()+1e-10
            _, opt = product_optimum(d)
            assert opt*c.mean()**(2*d) < n*n*b


def torsion_table():
    for d in (2, 3, 4, 8, 32, 128, 512):
        value = continuum(d)
        a, opt = product_optimum(d)
        assert value < opt
        print(f"D={d}  product parameter={a:.8f}  product={opt:.8f}")
        print(f"D={d}  continuum={value:.8f}  continuum/D={value/d:.8f}")
    for d, ell in ((2, 10), (2, 24), (2, 100), (2, 250), (3, 12), (3, 20), (4, 12)):
        t, upper = trial(d, ell, ell <= 24)
        lower = torsion_bound(d, ell)
        assert lower < upper
        print(f"D={d} ell={ell}  lower={lower:.7f} trial={upper:.7f} t={t:.4f}")


# theta, mu, lower and upper thresholds in billionths, then one integer
# per orbit of the first orientation under reflections and transpositions.
TRIALS = {
    (2, 9): (35903741, 83538575, 58311606, 58311608, [
        3324191847, 4238753525, 5808840513, 6159160243, 6648192873,
        5585109429, 7119451350, 9961414203, 10545866890, 11438705005,
        7046848952, 8987375982, 12771051432, 13503791208, 14699888335,
        7861178152, 10020556644, 14373156015, 15179910736, 16560518858,
        8126280362, 10361824303, 14910821913, 15744131520, 17189017516,
    ]),
    (2, 10): (36193355, 71721801, 48934849, 48934850, [
        2915601380, 3828409043, 5210959730, 5595324207, 6226246231, 6131159505,
        4942065680, 6514691929, 9038034611, 9697578200, 10866387530, 10670750948,
        6302987760, 8338383033, 11740127294, 12586881986, 14180051813, 13893759923,
        7137371248, 9461691693, 13454859293, 14412867200, 16296913879, 15941702396,
        7534634073, 9999478996, 14291533203, 15302097705, 17334759050, 16942699451,
    ]),
    (3, 6): (79880207, 184197555, 114847932, 114847933, [
        4534356271, 5065466474, 6311633684, 5959413563, 6991820188,
        7266436196, 8530381995, 9853737634, 8857918494, 10612714712,
        6996100525, 7691759589, 9812407772, 9108635004, 10787865327,
        11134107576, 13272374476, 15666475954, 13697465837, 16657126924,
        8083376998, 8824144044, 11382456226, 10488531260, 12537434452,
        12851271306, 15508100768, 18350561836, 15885788120, 19571340624,
    ]),
}
SCALE = 10**9


def shift(x, i, t):
    return x[:i] + (x[i]+t,) + x[i+1:]


def bonds(d, ell):
    return [(i, x) for i in range(d) for x in product(range(ell+1), repeat=d) if x[i]]


def coefficients(d, ell, values):
    """Check all nonempty translated intersections. Symmetry reduces to 0,0 and 0,1."""
    def key(i, x):
        return (min(x[i]-1, ell-x[i]),) + tuple(sorted(
            min(z, ell-z) for j, z in enumerate(x) if j != i
        ))
    edges = bonds(d, ell)
    keys = sorted({key(i, x) for i, x in edges})
    assert len(keys) == len(values) and min(values) > 0
    table = dict(zip(keys, values))
    w = [{x: table[key(i, x)] for i, x in edges if i == k} for k in (0, 1)]
    same, corner = defaultdict(int), defaultdict(int)
    for x, a in w[0].items():
        for b, c in zip(w, [same, corner]):
            for y, v in b.items():
                c[tuple(s-t for s, t in zip(x, y))] += a*v
    z = (0,)*d
    k0 = same.pop(z)
    k1 = same[shift(z, 0, 1)]
    k3 = corner[z]
    for u, v in product(range(2), repeat=2):
        assert corner[shift(shift(z, 0, u), 1, -v)] == k3
    assert max(same.values()) <= k3 == max(corner.values())
    k4 = Fraction(sum(w[0].values())**2, len(w[0]))
    return (k0+k3-2*k1)/k4, k4/k3


def positive(a):
    """Test positive definiteness by conservative integer Schur complements."""
    n = len(a)
    for k in range(n):
        row = a[k]
        pivot = row[k]
        assert pivot > 0, (n, k, pivot)
        for i in range(k+1, n):
            x = row[i]
            b = a[i]
            for j in range(i, n):
                b[j] -= (x*row[j]) // pivot
            # After flooring, each entry exceeds its exact value by < 1.
            # Subtracting the remaining order times I gives a lower matrix.
            b[i] -= n-k-1


def dual(d, ell, theta, mu, lower):
    """Certify the full comparison matrix, including nonsymmetric weight arrays."""
    assert theta >= -SCALE and mu >= 0
    edges = bonds(d, ell)
    count = len(edges)
    matrix = {}
    # Common denominator 4(D-1) * SCALE * count, plus guard digits for flooring.
    factor = 4*(d-1)
    for i, x in edges:
        row = {(i, x): factor*SCALE}
        for j in range(d):
            value = -2*(d-1)*(SCALE-theta) if j == i else 2*mu
            for u in (-1, 1):
                row[i, shift(x, j, u)] = value
            if j != i:
                for u, v in product(range(2), repeat=2):
                    row[j, shift(shift(x, i, -u), j, v)] = -(theta+mu)
        matrix[i, x] = row

    # Orthogonal parity blocks for the d commuting reflections.
    total = 0
    for parity in product((1, -1), repeat=d):
        index = {}
        basis = {}
        for i, x in edges:
            y = tuple(ell+(j == i)-s for j, s in enumerate(x))
            if any(p < 0 and s == t for p, s, t in zip(parity, x, y)):
                continue
            key = i, tuple(map(min, x, y))
            sign = (-1)**sum(p < 0 and s > t for p, s, t in zip(parity, x, y))
            basis[i, x] = index.setdefault(key, len(index)), sign
        n = len(index)
        total += n
        a = [[0]*n for _ in range(n)]
        ones = [0]*n
        for edge, (i, s) in basis.items():
            ones[i] += s
            for other, val in matrix[edge].items():
                if other in basis:
                    j, t = basis[other]
                    a[i][j] += s*t*val
        for i in range(n):
            for j in range(n):
                a[i][j] = (count*a[i][j]-factor*lower*ones[i]*ones[j])*10**10
        assert all(a[i][j] == a[j][i] for i in range(n) for j in range(i))
        positive(a)
    assert total == count


def rational_square(m):
    """Exact discrete torsion, reducing by the eight symmetries of the square."""
    def key(x):
        return tuple(sorted(min(i, m-1-i) for i in x))
    sites = list(product(range(m), repeat=2))
    classes = sorted({key(x) for x in sites})
    index = {x: i for i, x in enumerate(classes)}
    n = len(classes)
    rows = []
    for x in classes:
        row = [Fraction(0)] * (n+1)
        row[index[x]], row[-1] = Fraction(4), Fraction(1)
        for i, t in product(range(2), [-1, 1]):
            y = shift(x, i, t)
            if 0 <= y[i] < m:
                row[index[key(y)]] -= 1
        rows.append(row)
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n):
            if i != j and rows[j][i]:
                a = rows[j][i]
                rows[j] = [b-a*c for b, c in zip(rows[j], rows[i])]
    u = {x: rows[index[key(x)]][-1] for x in sites}
    assert all(4*t - sum(u.get(shift(x, i, j), 0)
                         for i, j in product(range(2), [-1, 1])) == 1 for x, t in u.items())
    return u


def square_constant(cutoff=4096):
    """Integer enclosure of the limiting square coefficient from the double sine series."""
    def atan_interval(q):
        terms = [Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(25)]
        return sum(terms[:-1]), sum(terms)

    a, b = atan_interval(5)
    c, d = atan_interval(239)
    lo_pi, hi_pi = 16*a-4*d, 16*b-4*c
    scale = 10**28
    squares = [j*j for j in range(1, cutoff+1, 2)]
    floor = sum(scale//(x*y*(x+y)) for x in squares for y in squares)
    lo_tau = 64*Fraction(floor, scale)/hi_pi**6
    hi_tau = 64*(Fraction(floor+len(squares)**2, scale)
                 + Fraction(4, 3*cutoff**3))/lo_pi**6
    lo, hi = 1/(2*hi_tau), 1/(2*lo_tau)
    print("Limiting square coefficient", float(lo), float(hi))
    return lo, hi


def check_plaquettes():
    """Exact certificate for two signed squares, using the squared amplitude."""
    for m in [2, 3, 4, 6, 8, 10]:
        u = rational_square(m)
        r = defaultdict(Fraction)
        for (x, y), a in u.items():
            for (s, t), b in u.items():
                r[x-s, y-t] += a*b
        t = sum(u.values())
        q, v, w = r[0, 0], r[1, 0], r[1, 1]
        assert 4*(q-v) == t and r[2, 0] <= 2*v-q <= w
        assert 0 <= r[2, 0]+3*q-4*v <= Fraction(m*m*(m+2), 8)
        tilt = (v-w)/(v+w)
        k = (1+tilt)*w
        assert (1-tilt)*v == k > 0 and 0 <= tilt <= m*m/(2*t)
        for (x, y), c in r.items():
            if x or y:
                weight = (1-tilt if (x+y) % 2 else 1+tilt)*c
                if max(abs(x), abs(y)) == 1:
                    assert weight == k
                else:
                    assert weight <= k
        mean = t*t/(m*m)
        threshold = ((1+tilt)*q-k)/mean
        lower = m*m/(2*t+Fraction(m*(m+1), 4))
        assert lower <= threshold <= (1+m*m/(2*t))*m*m/(2*t)
        if m == 10:
            assert Fraction("0.097132807") < lower <= threshold < Fraction("0.099773559")
            assert threshold/lower < Fraction("1.02719")
            assert mean/k*(Fraction("0.1024")-threshold) > Fraction("0.00236")
        print(f"Plaquettes m={m:2}: rounded lower {float(lower):.8f}, "
              f"trial {float(threshold):.8f}, prefactor {float(mean/k):.8f}")


def finite():
    for (d, ell), (theta, mu, lo, hi, table) in TRIALS.items():
        t, p = coefficients(d, ell, table)
        assert lo < SCALE*t < hi
        dual(d, ell, theta, mu, lo)
        print(f"D={d}, ell={ell}, optimum in ({lo}, {hi})/10^9, prefactor {float(p):.9f}")
        if (d, ell) == (2, 10):
            assert p*(Fraction("0.05473796")-t) > Fraction("0.00517061")
        if (d, ell) == (3, 6):
            assert p*(Fraction("0.13743112")-t) > Fraction("0.02252353")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificates require Python assertions.")
    finite()
    check_plaquettes()
    low, high = square_constant()
    assert Fraction("14.227076884") < low <= high < Fraction("14.227076885")
    if sys.argv[1:] == ["--exact"]:
        sys.exit(0)
    check_signed()
    check_mass()
    table()
    torsion_table()
    for d, sizes in [(2, (1, 2, 3, 16, 100)), (3, (1, 3, 8, 16)), (4, (1, 2, 5, 8))]:
        for m in sizes:
            upper = endpoint_test(d, m)
            assert upper >= torsion_bound(d, m+1)
        print(f"Endpoint test, d={d}, m={m}, scaled threshold {upper:.7f}")
