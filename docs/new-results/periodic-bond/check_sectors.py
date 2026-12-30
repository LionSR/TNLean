"""Independent exact checks of the periodic rank formulas (standard library only)."""

from fractions import Fraction
from itertools import chain
from math import prod
from random import Random

from check_boundary import Basis
from check_excitations import diagonal, evaluate, matrix, trace, traces


def units(d, *indices):
    return matrix(d, ((i, j, 1) for i, j in indices))


# Period one with a two-dimensional sector, period two with ranks 1 and 2,
# period three with three rank-one sectors.
BLOCKS = (
    (diagonal(1, 2), units(2, (0, 1), (1, 0))),
    (units(3, (0, 1), (1, 0)), units(3, (0, 2), (2, 0))),
    (units(3, (0, 1), (1, 2)), units(3, (2, 0))),
)
SECTORS = ((0, 0), (0, 1, 1), (0, 1, 2))


def advance(row, a):
    """Right multiplication on the simultaneous word space, without blocking."""
    updated = {}
    for (b, i, j), x in row.items():
        for k, y in BLOCKS[b][a][j].items():
            key = b, i, k
            updated[key] = updated.get(key, 0) + x*y
    return {k: x for k, x in updated.items() if x}


def wielandt(d):
    return d*(d-1)+1


def cyclic_length(d, p):
    return wielandt(d) if p == 1 else max(2*d, d*d//p)-1


def tuple_length(dims, periods):
    return (sum(cyclic_length(d, p) for d, p in zip(dims, periods))
            + (len(dims)-1)*max(dims, default=0))


def word_spaces(start, limit):
    current = [{(b, i, i): 1 for b, A in enumerate(BLOCKS) for i in range(len(A[0]))}]
    spaces = [current]
    for n in range(1, limit+1):
        columns = {(j, a): advance(x, a) for j, x in enumerate(current) for a in range(2)}
        current = [row for row, _ in Basis(columns).pivots.values()]
        allowed = {(b, i, j) for b, labels in enumerate(SECTORS)
                   for i, u in enumerate(labels) for j, v in enumerate(labels)
                   if (v-u-n) % (b+1) == 0}
        assert all(set(row) <= allowed for row in current)
        if n >= start:
            assert len(current) == len(allowed)
        spaces.append(current)
    return spaces


def trace_cut(left, right, weights):
    """The rank of the full word matrix equals that on row and column bases."""
    def pair(x, y):
        return sum(weights[b] * z * y.get((b, j, i), 0) for (b, i, j), z in x.items())

    matrix_rows = {i: {j: a for j, y in enumerate(right) if (a := pair(x, y))}
                   for i, x in enumerate(left)}
    return len(Basis(matrix_rows))


def check_spans():
    dims = [len(labels) for labels in SECTORS]
    periods = [len(set(labels)) for labels in SECTORS]
    start = tuple_length(dims, periods)
    assert start == 19 < wielandt(sum(dims)) == 57
    spaces = word_spaces(start, 396)
    tested = 0
    # Include both endpoints of the new interval and keep the long-ring tests.
    for lower, lengths in ((start, range(2*start, 2*start+13)), (384, range(777, 781))):
        for n in lengths:
            for weights in ((1, 2, -3), (1, 0, -1), (0, 2, 0), (0, 0, 0)):
                for k in range(lower, n-lower+1):
                    predicted = 0
                    for labels, p, c in zip(SECTORS, periods, weights):
                        if n % p == 0 and c:
                            predicted += sum(labels.count(u) * labels.count((u+k) % p)
                                             for u in range(p))
                    assert trace_cut(spaces[k], spaces[n-k], weights) == predicted
                    tested += 1
    assert tested == 548
    print(f"D=8, periods 1,2,3. Exact joint spans from {start} and {tested} cut ranks.")


def check_lengths():
    # Check the sector bounds without any hypothesis about a particular tensor.
    # d is the smallest bond that can have the given minimum, target and period.
    cases = 0
    for p in range(1, 33):
        for s in range(2, 17):
            for a in range(1, s+1):
                if p == 1 and a != s:
                    continue
                d = s + (p-1)*a
                cost = p*a*a
                assert cost <= d*d//p
                for k in range(max(d+1, cost), 257):
                    q = 1
                    while s**(2*q) <= k:
                        q += 1
                    w = wielandt(d)
                    length = max(2*w, min(2*wielandt(k), w+6*k))
                    assert w + 2*q*cost <= length <= 2*wielandt(k)
                    cases += 1
    print(f"Checked the alternating length inequality in {cases} cases.")


def check_alternating():
    # Enumerate actual binary configurations. Rows receive the first two sites
    # of each four-site segment. The last four sites all go to the columns.
    for b in (0, 1):
        for q in (1, 2, 3):
            rows = {}
            for w, a in traces(BLOCKS[b], 4*q+4):
                if a:
                    left = tuple(t for j, t in enumerate(w) if j < 4*q and j % 4 < 2)
                    right = tuple(t for j, t in enumerate(w) if j >= 4*q or j % 4 >= 2)
                    rows.setdefault(left, {})[right] = a
            assert len(Basis(rows)) == 4**q
        print(f"Period {b+1}. Alternating physical ranks 4, 16 and 64.")


def rotate(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def separating(v, sites):
    """Keep only the sites that raise the dimension of the coefficient space."""
    chosen = set()
    rows = [{i: 1 for i in range(len(v))}]
    for t in sites:
        columns = {(j, a): {i: val * v[i][t][a] for i, val in x.items() if v[i][t][a]}
                   for j, x in enumerate(rows) for a in range(2)}
        next_rows = [row for row, _ in Basis(columns).pivots.values()]
        if len(next_rows) > len(rows):
            chosen.add(t)
            rows = next_rows
    return chosen, len(rows)


def check_product_terms(n):
    # A two-cycle and a nonorthogonal three-cycle with rational entries.
    p2 = ((1, 0), (0, 1)) * (n//2)
    p3 = ((1, 1), (1, 2), (2, 1)) * (n//3)
    v = [rotate(w, s) for w, p in ((p2, 2), (p3, 3)) for s in range(p)]
    unit = [tuple(tuple(Fraction(x, sum(vec)) for x in vec) for vec in w) for w in v]
    r = len(v)
    assert n > 2*(r-1)**2 and len(set(v)) == r
    A, rank_A = separating(unit, range(n))
    B, rank_B = separating(unit, sorted(set(range(n))-A))
    assert rank_A == rank_B == r
    assert separating(unit, range(n//2))[1] == separating(unit, range(n//2, n))[1] == r
    bad = {(j-i) % n for i in A for j in A | B}
    assert max(len(A), len(B)) <= r-1
    assert len(bad) <= 2*(r-1)**2
    s = next(i for i in range(n) if i not in bad)
    C = sorted((t+s) % n for t in A)
    assert not set(C) & (A | B)
    moved = [rotate(w, -s) for w in unit]
    assert separating(moved, C)[1] == r
    assert separating(unit, C)[1] == r
    shifted = [rotate(w, 1) for w in unit]
    assert separating(shifted, C)[1] == r
    perm = [unit.index(w) for w in shifted]
    letters = tuple(matrix(r, ((i, perm[i], v[i][0][a]) for i in range(r))) for a in range(2))
    rng = Random(17)
    words = chain(((0,)*n, (1,)*n, (0, 1)*(n//2), (1, 0)*(n//2)),
                  (tuple(rng.randrange(2) for _ in range(n)) for _ in range(32)))
    for word in words:
        target = sum(prod(x[a] for x, a in zip(w, word)) for w in v)
        assert trace(evaluate(letters, word)) == target
    print(f"N={n}, five product terms. Separating sizes {len(A)}, {len(B)}, "
          f"middle rank {r}, virtual permutation {perm}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    check_spans()
    check_lengths()
    check_alternating()
    for n in (36, 2*wielandt(5), 300):
        check_product_terms(n)
