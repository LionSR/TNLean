"""Exact trace checks for periodic excitations. Run with Python 3 and assertions enabled.

Each matrix is a tuple of sparse rows. No spectral decompositions, floating-point
arithmetic or word reductions are used. The tests include every cyclic position.
"""

from bisect import bisect_right
from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def matrix(size, entries):
    rows = tuple({} for _ in range(size))
    for i, j, value in entries:
        if value:
            rows[i][j] = rows[i].get(j, 0) + value
    return tuple({j: a for j, a in row.items() if a} for row in rows)


def identity(d):
    return matrix(d, ((i, i, 1) for i in range(d)))


def diagonal(*values):
    return matrix(len(values), ((i, i, a) for i, a in enumerate(values)))


def entries(a):
    for i, row in enumerate(a):
        for j, value in row.items():
            yield i, j, value


def add(*terms):
    return matrix(len(terms[0]), (entry for a in terms for entry in entries(a)))


def scale(k, a):
    return matrix(len(a), ((i, j, k * v) for i, j, v in entries(a)))


def multiply(a, b):
    return matrix(len(a), ((i, k, v * w) for i, j, v in entries(a) for k, w in b[j].items()))


def kron(a, b):
    d = len(b)
    return matrix(len(a) * d, ((i * d + k, j * d + ell, v * w)
                                for i, j, v in entries(a) for k, ell, w in entries(b)))


def trace(a):
    return sum(row.get(i, 0) for i, row in enumerate(a))


def evaluate(a, word):
    result = identity(len(a[0]))
    for bit in word:
        result = multiply(result, a[bit])
    return result


def traces(a, n):
    def extend(acc, word):
        if len(word) == n:
            yield word, trace(acc)
        else:
            for bit, letter in enumerate(a):
                yield from extend(multiply(acc, letter), word + (bit,))
    yield from extend(identity(len(a[0])), ())


def clock(p, gap):
    d = max(p, gap)
    return (matrix(d, ((i, i + 1 if i + 1 < d else d - p, 1) for i in range(d))),
            matrix(d, [(gap - 1, 0, 1)]))


def choices(n):
    for p in range(2, n + 2):
        if gcd(p, n) == 1:
            for gap in range(n, 0, -p):
                if (p + 1) * gap > n:
                    yield p, gap


def near_square(n):
    m = isqrt(n) + 1
    delta = m * m - n
    p = m + isqrt(delta) + 1
    while gcd(p, n) != 1:
        p += 1
    return p, p + n % p if p <= n else n


def arithmetic(limit):
    omega = [0] * (limit + 1)
    primes = []
    for p in range(2, limit + 1):
        if not omega[p]:
            primes.append(p)
            for multiple in range(p, limit + 1, p):
                omega[multiple] += 1
    for n in range(1, limit + 1):
        s = isqrt(n)
        p, gap = near_square(n)
        h = 4 ** omega[n]
        b = isqrt(2 * s + 1)
        assert p <= s + 1 + b + h
        assert p + n % p <= s + 1 + b + h + 2 * b * h + h * h
        assert p > s and (gap - n) % p == 0 and n < (p + 1) * gap
        q = primes[bisect_right(primes, s)]
        if n % q == 0:
            q += n // q
        assert s < q <= 3 * s and gcd(n, q) == 1 and q + n % q < 6 * s
    print(f"Checked both period choices for all lengths through {limit}.")


def insertion(w, a, b):
    return tuple(add(kron(w[0], x), kron(w[1], y)) for x, y in zip(a, b))


def check_symmetric(n, r, w):
    f = tuple(Fraction((-1) ** i * (n + 2 * i), i + 3) for i in range(r + 1))
    a = (identity(r), matrix(r, ((i, i + 1, 1) for i in range(r - 1))))
    b = (matrix(r, [(0, 0, f[0] / n)]),
         matrix(r, ((i, 0, f[i + 1] / (i + 1)) for i in range(r))))
    for word, value in traces(insertion(w, a, b), n):
        k = sum(word)
        assert value == (f[k] if k <= r else 0), (n, r, word, value)


def check_tangent(n, w):
    # Two letters with injectivity length 2. Products of length two span M_2.
    a = (diagonal(1, 2), matrix(2, [(0, 1, 1), (1, 0, 1)]))
    b = (a[0], diagonal(0, 0))
    t = insertion(w, a, b)
    for word, value in traces(t, n):
        assert value == word.count(0) * trace(evaluate(a, word)), (n, word, value)

    # The degree-four annihilator A0^4 - 5 A0^2 A1^2 + 4 A1^4 = 0.
    def mark(tensor):
        return add(evaluate(tensor, (0, 0, 0, 0)),
                   scale(-5, evaluate(tensor, (0, 0, 1, 1))),
                   scale(4, evaluate(tensor, (1, 1, 1, 1))))

    assert mark(a) == diagonal(0, 0)
    c = diagonal(-6, 24)  # Derivative of this annihilator in direction b.
    signal = sum(trace(multiply(c, evaluate(a, v))) ** 2
                 for v in product((0, 1), repeat=n - 4))
    assert signal > 0
    idle = add(kron(t[0], a[0]), kron(t[1], a[1]))
    marked = kron(mark(t), c)
    # Block matrix of a literal four-site detector. Zeros count down to the
    # free state, so a mark spanning the periodic cut is handled automatically.
    zero = add(kron(matrix(4, [(0, 0, 1)]), idle),
               kron(matrix(4, ((i, i - 1, 1) for i in range(1, 4))), identity(len(idle))))
    one = kron(matrix(4, [(0, 3, 1)]), marked)
    for word, value in traces((zero, one), n):
        if sum(word):
            assert value == (signal if sum(word) == 1 else 0), (n, word, value)
    return signal


def check_radical(n):
    """Letters E_ij times 1 or epsilon in M_2(Q[epsilon]/epsilon^2)."""
    units = [matrix(2, [(i, j, 1)]) for i, j in product(range(2), repeat=2)]
    # The regular action keeps the column index unchanged.
    shift = matrix(2, [(0, 1, 1)])
    a = [kron(kron(x, identity(2)), y) for y in (identity(2), shift) for x in units]
    # The boundary reads twice the ordinary trace minus three times its epsilon part.
    c = kron(kron(identity(2), diagonal(1, 0)), matrix(2, [(0, 0, 2), (1, 0, -3)]))
    b = [scale(Fraction(1, n), multiply(c, x)) for x in a]
    t = insertion(clock(*min(choices(n), key=max)), a, b)
    for word, value in traces(t, n):
        degree = sum(i//4 for i in word)
        coefficient = 2 if degree == 0 else -3 if degree == 1 else 0
        target = coefficient * trace(evaluate(units, [i % 4 for i in word]))
        assert value == target
    # Mark epsilon times the identity. The residual is -3 times the quotient trace.
    idle = add(*(kron(t[i], unit) for i, unit in enumerate(units)))
    marked = kron(add(t[4], t[7]), scale(-3, identity(2)))
    for word, value in traces((idle, marked), n):
        if sum(word):
            assert value == (9 * 2**(n-1) if sum(word) == 1 else 0)
    print(f"N={n}, dual numbers over matrix units, checked all {8**n} traces and the quotient mark.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    arithmetic(100_000)
    count = 0
    for n in range(1, 13):
        for p, gap in choices(n):
            for word, value in traces(clock(p, gap), n):
                assert value == int(sum(word) == 1), (n, p, gap, word, value)
                count += 1
    print(f"Checked {count} binary traces for admissible clocks through length 12.")
    for n in range(1, 12):
        w = clock(*near_square(n))
        for r in range(1, min(n, 4) + 1):
            check_symmetric(n, r, w)
    print("Checked rational amplitudes for all cutoffs through min(4,N) at N = 1,...,11.")
    for n in (3, 4):
        check_radical(n)
    for n in (6, 7, 8, 9, 11):
        signal = check_tangent(n, clock(*near_square(n)))
        print(f"N = {n:2d}  four-site tangent detector signal = {signal}")


if __name__ == "__main__":
    main()
