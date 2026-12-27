"""Exact S3 Bell-bond checks. Run with python3 and assertions enabled."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product


def mul(a, b):
    return tuple(a[x] for x in b)


G = list(permutations(range(3)))
e, t, _, c, _, _ = G
assert mul(t, t) == e and mul(t, c) != mul(c, t)

# Numbers a + b z, z^2 + z + 1 = 0. Both qubit and qutrit phases fit.
zero = (0, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    a, b = x
    u, v = y
    return a * u - b * v, a * v + b * u - b * v


def conj(x):
    return x[0] - x[1], -x[1]


def check(q, grade, nums, copies):
    A = sum(nums)
    R = range(q)
    J = range(q * q)
    n = len(G)
    phases = [(1, 0), (-1, 0)] if q == 2 else [(1, 0), (0, 1), (-1, -1)]
    assert len(grade) == len(nums) == q * q and 2 * nums[0] > A

    # q Π_j in the R,L basis, built from the Weyl shift and phase.
    bond = {}
    for j in J:
        shift, phase = divmod(j, q)
        for r, s in product(R, repeat=2):
            x, y = (r + shift) % q, (s + shift) % q
            bond[j, r, s] = x, y, phases[phase * (r - s) % q]

    # Directly contract q A times the partially transposed state with swap.
    witness = zero
    for (j, r, s), (x, y, entry) in bond.items():
        if x == r and y == s:
            witness = add(witness, times((nums[j], 0), entry))
    assert witness[1] == 0
    assert Fraction(witness[0] - q * A, 2 * q * A) == Fraction(17, 37)

    # Strip off the common trailing matrix unit E_uv from q A B_f.
    # Every outgoing u,v gives exactly the same identities below.
    half = {}
    for f, g, r, s, h in product(G, G, R, R, G):
        D = defaultdict(lambda: zero)
        for j in J:
            if g == mul(grade[j], mul(f, h)):
                x, y, a = bond[j, r, s]
                D[x, y] = add(D[x, y], times((nums[j], 0), a))
        half[f, g, r, s, h] = list(D.items())

    # One-site horizontal trace agrees with the positive Bell mixture.
    for f in G:
        trace = defaultdict(lambda: zero)
        target = defaultdict(lambda: zero)
        for g, r, s in product(G, R, R):
            for (x, y), entry in half[f, g, r, s, g]:
                key = r, s, x, y
                trace[key] = add(trace[key], entry)
        for (j, r, s), (x, y, entry) in bond.items():
            if mul(grade[j], f) == e:
                key = r, s, x, y
                target[key] = add(target[key], times((n * nums[j], 0), entry))
        assert all(trace[k] == target[k] for k in trace.keys() | target.keys())

    # Left and right vertical Kraus sums. The E_uv factor contributes q.
    for f in G:
        left, right = defaultdict(lambda: zero), defaultdict(lambda: zero)
        for g, r, s, h in product(G, R, R, G):
            for ((x, y), a), ((u, v), b) in product(half[f, g, r, s, h], repeat=2):
                if x == u:
                    left[y, v] = add(left[y, v], times(conj(a), b))
                if y == v:
                    right[x, u] = add(right[x, u], times(a, conj(b)))
        for i, j in product(R, repeat=2):
            target = q * n * sum(x * x for x in nums) if i == j else 0
            assert left[i, j] == right[i, j] == (target, 0)

    # Contract two raw letters through the whole virtual alphabet (h,k,l).
    # Compare each entry with insertion of the inner Bell projector.
    triples = 0
    for f, u, g, r, s, b in product(G, G, G, R, R, G):
        lhs = defaultdict(lambda: zero)
        rhs = defaultdict(lambda: zero)
        for h, k, l in product(G, R, R):
            for (x, y), a in half[f, g, r, s, h]:
                for (v, w), d in half[u, h, k, l, b]:
                    key = x, y, k, l, v, w
                    lhs[key] = add(lhs[key], times(a, d))
        for j in J:
            target = mul(mul(f, grade[j]), u)
            for (x, y), a in half[target, g, r, s, b]:
                for k, l in product(R, repeat=2):
                    v, w, d = bond[j, k, l]
                    key = x, y, k, l, v, w
                    rhs[key] = add(rhs[key], times(times(a, d), (nums[j], 0)))
        assert all(lhs[key] == rhs[key] for key in lhs.keys() | rhs.keys())
        triples += q * q

    # Check refinement is stochastic for each output. Check contraction
    # branch probabilities for all flag copies, including split flags.
    flags = [(g, i) for g in G for i in range(copies[g])]
    p = {a: Fraction(1, n * copies[a[0]]) for a in flags}
    total = defaultdict(Fraction)
    for a, b, j in product(flags, flags, J):
        target = mul(mul(a[0], grade[j]), b[0])
        prob = n * p[a] * p[b] * Fraction(nums[j], A)
        total[target] += prob
        for i in range(copies[target]):
            mass = p[a] * p[b] * Fraction(nums[j], A * copies[target])
            assert prob * p[target, i] == mass
    assert all(total[g] == 1 for g in G)

    def coeff(g, L):
        return sum(nums[j] ** L for j in J if grade[j] == g)

    for r in range(1, 9):
        gap = coeff(e, r) * coeff(e, 3 * r) - coeff(e, 2 * r) ** 2
        assert gap == (3 if q == 3 else 1) * 71**r * (71**r - 1) ** 2
    scale_sq = n * sum(x * x for x in nums)
    assert scale_sq == (81 * 394 if q == 3 else 30264)
    print(
        f"d={len(flags) * q**2}, D={n * q**2}, {triples} fusion identities, "
        f"normalized denominator sqrt({scale_sq}), negativity >= 17/37"
    )


def consecutive_ring_control():
    """Exact Z/3 example. One full ring and every proper marginal can agree."""

    def ring(b, n):
        return {
            w: Fraction(int((sum(w) - n * b) % 3 == 0), 3 ** (n - 1))
            for w in product(range(3), repeat=n)
        }

    for b in (0, 1):
        for u, v, z in product(range(3), repeat=3):
            # Compare all virtual entries before closure, on the coarse flag z.
            single = Fraction(int((u - v - z + b) % 3 == 0), 3)
            terms = [
                Fraction(int((u - v - x - y + 2 * b) % 3 == 0), 9)
                for x, y in product(range(3), repeat=2)
                if (x + y - b) % 3 == z
            ]
            assert sum(terms) == single and terms == [single / 3] * 3
        for n in range(2, 7):
            weights = ring(b, n)
            assert sum(weights.values()) == 1
            for k in range(1, n):
                marginal = defaultdict(Fraction)
                for w, p in weights.items():
                    marginal[w[:k]] += p
                assert set(marginal.values()) == {Fraction(1, 3**k)}
            assert (ring(0, n) == ring(1, n)) == (n % 3 == 0)
    print("Z/3 control: same proper marginals, third rings agree, second rings differ")


def two_site_control():
    """Two-site rings see inversion. The ordered splitting law sees multiplication."""

    # Q8 = <i,j | i^4=1, j^2=i^2, ji=i^-1 j>. Encode i^r j^s by r+4s.
    def quaternion(a, b):
        r, s = a % 4, a // 4
        u, v = b % 4, b // 4
        return (r + (-1) ** s * u + 2 * s * v) % 4 + 4 * ((s + v) % 2)

    # Match inverse pairs (1,7),(2,6),(3,5) and the two self-inverses.
    match = (0, 1, 4, 5, 2, 7, 6, 3)
    group = range(8)
    assert sorted(match) == list(group)
    for a, b, z in product(group, repeat=3):
        assert quaternion(quaternion(a, b), z) == quaternion(a, quaternion(b, z))
        assert ((a + b) % 8 == 0) == (quaternion(match[a], match[b]) == 0)
        assert sum(quaternion(x, y) == z for x, y in product(group, repeat=2)) == 8
    assert quaternion(1, 4) != quaternion(4, 1)
    print("C8 and Q8: identical two-site rings, different splitting laws")


if __name__ == "__main__":
    two_site_control()
    consecutive_ring_control()
    check(2, [e, e, t, c], [71, 1, 1, 1], {g: 1 for g in G})
    trans = [g for g in G if g != e and mul(g, g) == e]
    cycles = [g for g in G if mul(g, g) != e]
    check(
        3,
        [e] * 4 + trans + cycles,
        [71, 1, 1, 1, 7, 7, 7, 8, 8],
        {g: 1 if g == e else 2 for g in G},
    )
