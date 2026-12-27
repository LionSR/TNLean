"""Independent exact checks for docs/new-results/regular-boundary.md.

Run with Python 3 and the standard library. The partial transpose is represented
by its convolution kernel over G x G. No dense operators or floating point.
"""

from collections import Counter
from itertools import product
from fractions import Fraction


def check_spectrum(name, elements, mul, spectrum, power_count):
    """Check associativity, orders, an annihilator and enough independent traces."""
    e = elements[0]
    assert all(mul(e, a) == mul(a, e) == a for a in elements)
    assert all(mul(mul(a, b), c) == mul(a, mul(b, c))
               for a, b, c in product(elements, repeat=3))
    inv = {a: b for a, b in product(elements, repeat=2) if mul(a, b) == e}
    assert len(inv) == len(elements)
    assert sum(a == inv[a] for a in elements) == power_count
    # The nonscaled partial transpose is sum_(g in G) L_(g^-1,g).
    q = len(elements)
    assert sum(spectrum.values()) == q * q
    def times_kernel(a):
        result = Counter()
        for (x, y), c in a.items():
            for g in elements:
                result[mul(x, inv[g]), mul(y, g)] += c
        return result

    # Distinct candidate eigenvalues give an invertible Vandermonde system.
    power = Counter({(e, e): 1})
    poly = power
    moments = []
    for k, root in enumerate(spectrum, 1):
        power = times_kernel(power)
        moments.append(q*q*power[e, e])
        assert moments[-1] == sum(m*t**k for t, m in spectrum.items())
        new = times_kernel(poly)
        for key, c in poly.items():
            new[key] -= root*c
        poly = {key: c for key, c in new.items() if c}
    assert not poly
    ideal = Fraction(sum(-t*m for t, m in spectrum.items() if t < 0), q*q)
    print(f"{name}  traces {moments}  swap {Fraction(power_count, q)}  negativity {ideal}")


def small_groups():
    # Normal forms r^a s^b, with s^2=1 except in the quaternion group.
    for name, r, twist, swaps in [("S3", 3, 0, 4), ("D4", 4, 0, 6), ("Q8", 4, 2, 2)]:
        def mul(x, y):
            a, b = x
            c, d = y
            return ((a + (-1)**b*c + twist*b*d) % r, b ^ d)

        spectrum = {2*r: 2*r-4, r: 12, -r: 4, 0: (2*r)**2-2*r-12}
        check_spectrum(name, list(product(range(r), range(2))), mul, spectrum, swaps)

    triples = list(product(range(3), repeat=3))
    for heisenberg in (False, True):
        def mul(x, y):
            a, b, c = x
            d, f, g = y
            return ((a+d) % 3, (b+f) % 3, (c+g+heisenberg*a*f) % 3)

        assert all(mul(mul(x, x), x) == triples[0] for x in triples)
        if heisenberg:
            check_spectrum("UT3(F3)", triples, mul, {27: 9, 9: 108, -9: 54, 0: 558}, 1)
        else:
            check_spectrum("F3^3", triples, mul, {27: 27, 0: 702}, 1)


def paired_lines():
    p = 7
    s, t = (frozenset([(1, 0), (0, 1), (1, 1), (a, 1)]) for a in (2, 3))

    def line(x, y):
        return (x*pow(y, -1, p) % p, 1) if y % p else (1, 0)

    orbit = Counter()
    for a, b, c, d in product(range(p), repeat=4):
        if (a*d - b*c) % p:
            orbit[frozenset(line(a*x+b*y, c*x+d*y) for x, y in s)] += 1
    assert sum(orbit.values()) == 2016 and len(orbit) == 42 and t not in orbit
    print(f"GL(2,7)  {sum(orbit.values())} matrices  orbit size {len(orbit)}  T outside orbit")
    for lines in (s, t):
        degrees = Counter()
        ranks = Counter()
        for a, b in product(range(p), repeat=2):
            r = sum(bool((a*x+b*y) % p) for x, y in lines)
            ranks[2*r] += 1
            degrees[p**r] += p**(2*len(lines)-2*r)
        assert ranks == {0: 1, 6: 24, 8: 24}
        assert degrees == {1: 5764801, 343: 1176, 2401: 24}
        assert sum(d*d*m for d, m in degrees.items()) == 282475249 == p**10
    print(f"Both pencils  ranks {dict(ranks)}  degrees {dict(degrees)}")


if __name__ == "__main__":
    small_groups()
    paired_lines()
