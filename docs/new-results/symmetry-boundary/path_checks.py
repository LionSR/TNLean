"""Finite checks for the path criterion. Python standard library only."""

from collections import Counter
from itertools import permutations, product


def mul(x, y):
    return tuple(x[i] for i in y)


def cycles(x):
    remaining = set(range(len(x)))
    parts = []
    while remaining:
        i = min(remaining)
        n = 0
        while i in remaining:
            remaining.remove(i)
            i = x[i]
            n += 1
        parts.append(n)
    return tuple(sorted(parts))


def subgroup(generators, one):
    result = {one}
    frontier = [one]
    while frontier:
        x = frontier.pop()
        for g in generators:
            y = mul(g, x)
            if y not in result:
                result.add(y)
                frontier.append(y)
    return frozenset(result)


def subgroups(group, one):
    start = frozenset((one,))
    seen = {start}
    todo = [start]
    while todo:
        h = todo.pop()
        yield h
        for g in group - h:
            k = subgroup(h | {g}, one)
            if k not in seen:
                todo.append(k)
                seen.add(k)


def twelve_point_actions():
    s4 = list(permutations(range(4)))
    swap = (1, 0, 3, 2)

    def representative(g):
        return min(g, mul(g, swap))

    cosets = sorted({representative(g) for g in s4})

    def action(g):
        return tuple(cosets.index(representative(mul(g, h))) for h in cosets)

    even = [g for g in s4 if len(cycles(g)) % 2 == 0]
    regular = {tuple(even.index(mul(g, h)) for h in even) for g in even}
    return {action(g) for g in s4}, action(swap), regular


def extra_stabilizers(d, one):
    # A stabilizer in an admissible overgroup is elementary abelian.
    # Each element commutes with d and fixes 0. Permute the remaining
    # fixed points, then the 2-cycles, with both choices of orientation.
    fixed = [i for i in one if d[i] == i and i != 0]
    pairs = [(i, d[i]) for i in one if i < d[i]]
    assert len(fixed) == 3 and len(pairs) == 4
    for fs, pr, flips in product(permutations(fixed), permutations(pairs),
                                 product((0, 1), repeat=len(pairs))):
        e = list(one)
        for i, j in zip(fixed, fs):
            e[i] = j
        for (a, b), (c, f), bit in zip(pairs, pr, flips):
            e[a], e[b] = (f, c) if bit else (c, f)
        e = tuple(e)
        assert e[0] == 0 and mul(e, d) == mul(d, e)
        yield e


def four_point_actions():
    # Encode (a,b) by a+2b, and its dual the same way.
    vrot = (0, 2, 3, 1)
    frot = (0, 3, 1, 2)

    def pairing(f, v):
        return (f & v).bit_count() % 2

    def compose(x, y):
        v, f, z, s = x
        w, h, t, r = y
        for _ in range(s):
            w, h = vrot[w], frot[h]
        return v ^ w, f ^ h, z ^ t ^ pairing(f, w), (s + r) % 3

    for f, v in product(range(4), repeat=2):
        assert pairing(frot[f], vrot[v]) == pairing(f, v)
    group = list(product(range(4), range(4), range(2), range(3)))
    unit = (0, 0, 0, 0)
    inverse = {x: next(y for y in group if compose(x, y) == unit) for x in group}
    assert all(compose(inverse[x], x) == unit for x in group)

    def conjugates(q):
        return {frozenset(compose(compose(g, h), inverse[g]) for h in q)
                for g in group}

    h = frozenset((v, 2 * (v & 1), z, 0) for v, z in product(range(4), range(2)))
    k = frozenset((v, 0, 0, 0) for v in range(4))
    j = frozenset(x for x in group if x[0] == 0)
    for q in (h, k, j):
        assert all(compose(x, y) in q for x, y in product(q, repeat=2))
    assert len(j) == 24 and len(j & h) == 2 and len(j & k) == 1
    allowed = frozenset().union(*conjugates(h))
    assert k < allowed and not any(k <= p for p in conjugates(h))
    assert {z for z in allowed if z[0] == 0} == j & h
    assert all(x[3] == 0 for x in allowed)

    def enlarge(q, x):
        # Adjoin x and reject immediately on leaving the allowed flux list.
        result = set(q)
        frontier = [x]
        while frontier:
            y = frontier.pop()
            if y not in allowed:
                return None
            if y not in result:
                result.add(y)
                frontier.extend(compose(a, y) for a in result)
                frontier.extend(compose(y, a) for a in result)
        return frozenset(result)

    groups = {frozenset({unit})}
    stack = list(groups)
    while stack:
        p = stack.pop()
        for x in allowed - p:
            q = enlarge(p, x)
            if q is not None and q not in groups:
                groups.add(q)
                stack.append(q)

    def count(q):
        # All allowed subgroups act by translations, so all orbits have one size.
        return 4 // len({x[0] for x in q})

    def component(q, bound):
        # Include all conjugates as well as actual subgroup inclusions.
        result = {q}
        frontier = [q]
        while frontier:
            p = frontier.pop()
            adjacent = conjugates(p) | {r for r in groups if p < r or r < p}
            for r in adjacent - result:
                assert r in groups
                if count(r) <= bound:
                    result.add(r)
                    frontier.append(r)
        return result

    assert h in groups and k in groups
    assert component(h, 1) == conjugates(h)
    assert all(len(p & j) == 2 for p in component(h, 1))
    assert count(h) == count(k) == 1 and count(h & k) == 2
    assert k in component(h, 2)
    print(f"Four points: |G|={len(group)}, |U|={len(allowed)},"
          f" {len(groups)} allowed subgroups, minimum peak count 2.")


def reverse_arrow():
    # F4 in the basis (1, alpha), with alpha^2=1+alpha.
    field = range(4)

    def times(x, y):
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return (a * c ^ b * d) | ((a * d ^ b * c ^ b * d) << 1)

    def square(x):
        return times(x, x)

    def trace(x):
        return x ^ square(x)

    def pair(x, y):
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return a * c ^ a * d ^ b * d

    def compose(x, y):
        v, m, z, s = x
        w, n, t, r = y
        n, t = times(s, n), times(s, t)
        return v ^ w, m ^ n, z ^ t ^ times(v, n), times(s, r)

    units = (1, 2, 3)
    group = list(product(field, field, field, units))
    one = (0, 0, 0, 1)
    inverse = {x: next(y for y in group if compose(x, y) == one) for x in group}
    assert len(inverse) == 192 and all(compose(inverse[x], x) == one for x in group)
    j = {g for g in group if not g[0]}
    k = {(v, square(v), z, 1) for v, z in product(field, repeat=2)}
    h = {x for x in k if trace(x[2]) == ((x[0] & 1) * (x[0] >> 1))}
    for q in (h, k, j):
        assert all(compose(x, y) in q for x, y in product(q, repeat=2))
    assert h < k and (len(h), len(k), len(j)) == (8, 16, 48)
    assert len(j & h) == 2 and len(j & k) == 4
    assert {compose(x, x) for x in h - j} == (j & h) - {one}
    assert {x[0] for x in h} == set(field)

    def saturation(q):
        return {compose(compose(g, h), inverse[g]) for g in group for h in q}

    assert saturation(k) == saturation(h)
    # Check the pulled-back cocycle on the whole 48-element stabilizer.
    def beta(x, y):
        return pair(x[2], times(x[3], y[2]))

    values = {(x, y): beta(x, y) for x in j for y in j}
    law = {(x, y): compose(x, y) for x in j for y in j}
    assert all(values[x, y] ^ values[law[x, y], z]
               == values[y, z] ^ values[x, law[y, z]]
               for x, y, z in product(j, repeat=3))

    def radical(q):
        return {x for x in q if all(beta(x, y) == beta(y, x) for y in q)}

    assert radical(j & k) == {one} and radical(j & h) == j & h
    print(f"Reverse arrow: equal {len(saturation(h))}-element flux unions,"
          " 48^3 cocycle tests, counts 2 and 1.")


def ising_bond():
    # Work in the X basis. A half-line parity twist flips just one bond.
    pm = (-1, 1)
    for n in range(2, 9):
        for cut in range(1, n):
            def cost(w):
                return sum(x != y for x, y in zip(w, w[1:]))

            fixed = [w for w in product(pm, repeat=n) if w[0] == w[-1] == 1]
            opposite = [w[:cut] + tuple(-x for x in w[cut:]) for w in fixed]
            assert all(cost(u) - cost(w) == w[cut-1] * w[cut]
                       for w, u in zip(fixed, opposite))
            assert min(map(cost, opposite)) == 1
            assert all(cost(u) % 2 == 1 for u in opposite)
    print("Ising bond: every cut through eight sites has twisted threshold 1.")


def run():
    ising_bond()
    four_point_actions()
    reverse_arrow()
    h, d, k = twelve_point_actions()
    one = tuple(range(12))
    assert Counter(map(cycles, h)) == {
        (1,) * 12: 1, (2,) * 6: 6, (1,) * 4 + (2,) * 4: 3,
        (3,) * 4: 8, (2, 2, 4, 4): 6,
    }
    assert Counter(map(cycles, k)) == {(1,) * 12: 1, (2,) * 6: 3, (3,) * 4: 8}
    assert {g[0] for g in k} == {g[0] for g in h} == set(one)
    assert sum(g[0] == 0 for g in h) == 2
    assert sum(g[0] == 0 for g in k) == 1
    allowed = set(map(cycles, h))
    assert set(map(cycles, k)) < allowed

    # Every subgroup is generated by adjoining single elements.
    all_groups = list(subgroups(h, one))
    assert len(all_groups) == 30
    transitive = [g for g in all_groups if len({x[0] for x in g}) == 12]
    assert transitive == [h]

    # An extra stabilizer element would give an immediate bad product.
    total = set(extra_stabilizers(d, one))
    possible = {e for e in total - h
                if mul(e, e) == one and cycles(e) in allowed
                and cycles(mul(e, d)) in allowed}
    assert (len(total), len(possible)) == (2304, 84)
    assert all(any(cycles(mul(e, g)) not in allowed for g in h)
               for e in possible)
    print("Boundary paths: 30 subgroups, 2304 stabilizer candidates,"
          " 84 extra involutions all excluded by one product.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    run()
