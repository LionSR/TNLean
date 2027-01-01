"""Finite exact tests for the threshold realization and its two ingredients."""

from collections import Counter
from itertools import combinations, product

from sympy import zeros


def ising_fusion(a, b):
    if a == b == 2:
        return (0, 1)
    if 2 in (a, b):
        return (2,)
    return (a ^ b,)


def fusion_costs():
    # Products in the order dual to a configuration, including every
    # multiplicity. Compare the cost computed from strings with the tests
    # on all single channels. The noninvertible sigma has two outputs.
    def multiply(seq):
        labels = Counter({0: 1})
        for a in reversed(seq):
            out = Counter()
            for b, n in labels.items():
                for c in ising_fusion(b, a):
                    out[c] += n
            labels = out
        return labels

    small = range(3)
    assert multiply((2,)*6) == Counter({0: 4, 1: 4})
    configs = [(s, multiply(s)) for n in range(6) for s in product(small, repeat=n)]
    allowed = 0
    for psi, sigma in product(range(7), range(4)):
        e = (0, psi, sigma)
        compatible = all(e[c] <= e[a]+e[b] for a, b in product(small, repeat=2)
                         for c in ising_fusion(a, b))
        computed = tuple(min(sum(e[a] for a in s) for s, counts in configs if counts[b])
                         for b in small)
        assert compatible == (psi <= 2*sigma) == (computed == e)
        assert computed == (0, min(psi, 2*sigma), sigma)
        allowed += compatible
    print(f"Ising: {allowed} allowed and {28-allowed} rejected tables, {len(configs)} inputs.")


def hopping():
    # Compare the ordered-particle walk including the adjacent-particle
    # penalty with the antisymmetric power of the one-body generator.
    # Gauge away the hopping phase on an interval. The particle species
    # and their fusion tree do not enter this matrix.
    tests = 0
    for n in range(2, 8):
        one = zeros(n)
        for i in range(n-1):
            one[i, i] += 1
            one[i+1, i+1] += 1
            one[i+1, i] = one[i, i+1] = -1
        one[0, 0] += 1
        for k in range(1, n+1):
            basis = list(combinations(range(n), k))
            idx = {s: i for i, s in enumerate(basis)}
            many = zeros(len(basis))
            wedge = zeros(len(basis))
            for col, s in enumerate(basis):
                many[col, col] += int(0 in s)
                for i in range(n-1):
                    left, right = i in s, i+1 in s
                    many[col, col] += int(left)+int(right)
                    if left != right:
                        target = tuple(sorted(set(s) ^ {i, i+1}))
                        many[idx[target], col] -= 1
                for pos, i in enumerate(s):
                    for j in range(n):
                        if one[j, i] == 0 or (j != i and j in s):
                            continue
                        t = s[:pos] + (j,) + s[pos+1:]
                        parity = sum(x > y for x, y in combinations(t, 2)) % 2
                        wedge[idx[tuple(sorted(t))], col] += (-1)**parity*one[j, i]
            assert many == wedge and many.det(method="domain-ge") != 0
            tests += 1
    print(f"Hard-core gas: {tests} open blocks through seven sites, no zero modes.")


def gluing():
    # Vec_(Z/8) center. A=< (2,4) > is isotropic for q(a,b)=ab/8.
    # Its annihilator is measured by k(a,b)=2a+b mod 4.
    group = list(product(range(8), repeat=2))
    def add(x, y):
        return ((x[0]+y[0]) % 8, (x[1]+y[1]) % 8)
    def pair(x, y):
        return (x[0]*y[1]+x[1]*y[0]) % 8
    def k(x):
        return (2*x[0]+x[1]) % 4
    algebra = {(2*i, 4*i % 8) for i in range(4)}
    assert all(a*b % 8 == 0 for a, b in algebra)
    def proj(x):
        return min(add(x, a) for a in algebra)
    t = sorted({proj(x) for x in group})
    residual = {x for x in t if all(pair(x, a) == 0 for a in algebra)}
    assert residual == {x for x in t if k(x) == 0}
    assert len(t) == 16 and len(residual) == 4
    assert all(k(proj(x)) == k(x) for x in group)
    assert {x for x in group if proj(x) == (0, 0)} == algebra
    # Restriction of the induced Hilbert space J_y, keeping both labels.
    decomps = {y: {(proj(add(y, (-a, -b))), (a, b)) for a, b in residual} for y in t}
    assert len(set().union(*decomps.values())) == len(t)*len(residual)
    assert all((y, (0, 0)) in decomps[y] for y in t)
    sizes = set()
    count = 0
    for rest in product(range(4), repeat=3):
        e = (0,)+rest
        if not all(e[(a+b) % 4] <= e[a]+e[b] for a, b in product(range(4), repeat=2)):
            continue
        count += 1
        soft = {x for x in t if e[k(x)] == 0}
        b0 = {a for a in algebra if all(pair(x, a) == 0 for x in soft)}
        assert {x for x in t if all(pair(x, a) == 0 for a in b0)} == soft
        assert len(b0)*len(soft) == len(t)
        sizes.add(len(b0))
        for y in t:
            assert {e[k(x)] for x, _ in decomps[y]} == {e[k(y)]}
    assert sizes == {1, 2, 4}
    print(f"Diagonal gluing: {count} tables, 16 sectors, 4 local and 3 possible subalgebras.")


def nonsplit():
    # A dyonic boson in the center of Vec_(Z/4). Its local modules
    # have twists (1,1,i,-i), and no complement among all modules.
    def rep(x, y):
        return min((x % 4, y % 4), ((x+2) % 4, (y+2) % 4))
    def add(u, v):
        return rep(u[0]+v[0], u[1]+v[1])
    t = sorted({rep(x, y) for x, y in product(range(4), repeat=2)})
    local = {u for u in t if sum(u) % 2 == 0}
    zero = (0, 0)
    assert len(t) == 8 and len(local) == 4
    assert sorted(a*b % 4 for a, b in local) == [0, 0, 1, 3]
    assert {u for u in t if add(u, u) == zero} == local
    assert {add(u, u) for u in t if u not in local} == {rep(2, 0)}
    # Enumerate possible thresholds 0,1,2 on every nonlocal label
    # independently. All four must be equal.
    tables = []
    for costs in product(range(3), repeat=4):
        values = dict.fromkeys(local, 0)
        values.update(zip(sorted(set(t)-local), costs, strict=True))
        if all(values[add(x, y)] <= values[x]+values[y] for x, y in product(t, repeat=2)):
            tables.append(costs)
    assert tables == [(m,)*4 for m in range(3)]
    print("Dyonic Z/4: double semion local sectors, 3 of 81 tables and no complement.")


def motzkin(colors, max_n):
    # Vec_(Z/2), with or without the extra binary tag.
    # The coefficient ratio for one color relative to 00 is 1/sqrt(colors).
    # Work with exponents of sqrt(colors), imposing all local equations.
    letters = range(-colors, colors+1)
    totals = []
    for n in range(1, max_n+1):
        unseen = set(product(letters, repeat=n))
        survivors = []
        while unseen:
            start = unseen.pop()
            todo = [start]
            exponent = {start: 0}
            forbidden = False
            while todo:
                w = todo.pop()
                forbidden |= w[0] < 0 or w[-1] > 0
                for i in range(n-1):
                    a, b = w[i:i+2]
                    links = []
                    if a == b == 0:
                        links = [(v, -v, -1) for v in range(1, colors+1)]
                    elif a*b == 0:
                        links = [(b, a, 0)]
                    elif a > 0 > b:
                        if a != -b:
                            forbidden = True
                        else:
                            links = [(0, 0, 1)]
                    for x, y, delta in links:
                        candidate = w[:i]+(x, y)+w[i+2:]
                        value = exponent[w]+delta
                        if candidate in unseen:
                            unseen.remove(candidate)
                            exponent[candidate] = value
                            todo.append(candidate)
                        assert exponent[candidate] == value
            if not forbidden:
                survivors.append(exponent)
        assert len(survivors) == 1
        coeff = survivors[0]
        base = coeff[(0,)*n]
        counts = Counter()
        for w, value in coeff.items():
            levels = []
            for x in w:
                if x > 0:
                    levels.append(x)
                elif x < 0:
                    assert levels.pop() == -x
            assert not levels
            signs = tuple((x > 0)-(x < 0) for x in w)
            pairs = signs.count(1)
            assert value == base-pairs
            counts[signs] += 1
        assert all(m == colors**s.count(1) for s, m in counts.items())
        totals.append(len(counts))
    assert totals == [1, 2, 4, 9, 21, 51, 127][:max_n]
    words = sum(len(letters)**n for n in range(1, max_n+1))
    print(f"Pairs with {colors} colors: one kernel vector at each length, {words}"
          f" tested words and sign counts {totals}.")


def guards():
    # Two offsets in a shared exterior force a repeated tail.
    # With two independent tags the finite probability is exactly 2^-n.
    count = 0
    for n, offset in product(range(1, 11), range(1, 5)):
        words = product(range(2), repeat=n+offset)
        equal = sum(x[:n] == x[offset:] for x in words)
        assert equal == 2**offset
        count += 1
    print(f"Exterior tags: {count} shifted coincidences with exact probability 2^-length.")


def run():
    fusion_costs()
    hopping()
    gluing()
    nonsplit()
    motzkin(4, 5)
    motzkin(2, 7)
    guards()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    run()
