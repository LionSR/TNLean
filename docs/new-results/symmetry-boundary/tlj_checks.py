"""Exact tests for open critical Temperley-Lieb-Jones chains. Requires SymPy."""

from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction

from sympy import Rational, expand, simplify, sqrt, zeros
from sympy.polys.matrices import DomainMatrix


def tlj_bonds(k, delta, n, end):
    weights = [0, 1]
    for _ in range(k + 1):
        weights.append(simplify(delta * weights[-1] - weights[-2]))
    assert weights[-1] == 0
    paths = [(1,)]
    for _ in range(2 * n):
        paths = [(*run, j) for run in paths for j in (run[-1] - 1, run[-1] + 1)
                 if 1 <= j <= k + 1]
    paths = [run for run in paths if run[-1] == end + 1]
    labels = {path: i for i, path in enumerate(paths)}
    bonds = []
    for i in range(1, 2 * n):
        mat = zeros(len(paths))
        for x, col in labels.items():
            if x[i - 1] != x[i + 1]:
                continue
            a, b = x[i - 1:i + 1]
            val = simplify(weights[b] / (delta * weights[a]))
            for j in (a - 1, a + 1):
                to = (*x[:i], j, *x[i + 1:])
                if to in labels:
                    mat[labels[to], col] = val
            if b == a + 1 and a > 1:
                lower = (*x[:i], a - 1, *x[i + 1:])
                assert mat[labels[lower], col].is_positive
        bonds.append(mat)
    return bonds


def tlj_open():
    # Evans, section 8.1. Similarity by the square roots of the path
    # weights removes square roots of individual quantum dimensions.
    counts = []
    for k, delta in [(2, sqrt(2)), (3, (1 + sqrt(5)) / 2), (4, sqrt(3))]:
        bonds = tlj_bonds(k, delta, 4, 0)
        counts.append(bonds[0].rows)
        for mat in bonds:
            assert simplify(mat**2 - mat).is_zero_matrix
        for i, m in enumerate(bonds):
            for j, n in enumerate(bonds):
                if abs(i - j) == 1:
                    assert simplify(delta**2 * m * n * m - m).is_zero_matrix
                if abs(i - j) > 1:
                    assert m * n == n * m
        graph = sum(bonds, zeros(counts[-1]))
        reached = [0]
        for i in reached:
            for j in range(counts[-1]):
                if graph[j, i] != 0 and j not in reached:
                    reached.append(j)
        assert len(reached) == counts[-1]
    assert counts == [8, 13, 14]
    print(f"Open TLJ: exact relations and connected vacuum blocks of dimensions {counts}.")


def algebraic_sign(x):
    """All matrix entries after the diagonal similarity lie in Q(sqrt(5))."""
    x = expand(x)
    a, b = x.coeff(sqrt(5), 0), x.coeff(sqrt(5))
    assert a.is_Rational and b.is_Rational and a + b * sqrt(5) == x
    if a * a > 5 * b * b:
        return 1 if a > 0 else -1
    return 1 if b > 0 else (-1 if b < 0 else 0)


def root_interval(graph, position):
    # Descartes' count for a real-rooted polynomial is exact. Shift by
    # a rational trial point to count eigenvalues strictly above it.
    matrix = DomainMatrix.from_Matrix(graph, extension=True).to_field()
    domain = matrix.domain
    coeffs = matrix.charpoly()

    def count_above(point):
        pt = domain.from_sympy(point)
        poly = [domain.one]
        for c in coeffs[1:]:
            poly = [poly[0]] + [x * pt + y for x, y in zip(poly, poly[1:])] + [poly[-1] * pt + c]
        signs = [algebraic_sign(domain.to_sympy(x)) for x in poly if x]
        return sum(x * y < 0 for x, y in zip(signs, signs[1:]))

    lo, hi = Rational(-1), Rational(8)
    assert count_above(lo) == graph.rows and count_above(hi) == 0
    for _ in range(11):
        mid = (lo + hi) / 2
        if count_above(mid) >= position:
            lo = mid
        else:
            hi = mid
    return lo, hi


def tlj_order():
    for k, delta in [(2, sqrt(2)), (3, (1 + sqrt(5)) / 2), (4, sqrt(3))]:
        for n in (2, 3, 4):
            def transfer_score(end):
                bonds = tlj_bonds(k, delta, n, end)
                return sum(bonds, zeros(bonds[0].rows))

            vacuum = transfer_score(0)
            first = root_interval(vacuum, 1)
            second = root_interval(vacuum, 2)
            charged = root_interval(transfer_score(2), 1)
            assert first[0] > charged[1] and charged[0] > second[1]
            if k == 4:
                assert second[0] > root_interval(transfer_score(4), 1)[1]
    print("Open TLJ: exact vacuum and end-charge gap ordering for k=2,3,4 and N=2,3,4.")


def clusters(size, edges):
    parent = list(range(size))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, j in edges:
        parent[find(i)] = find(j)
    return tuple(find(i) for i in range(size))


@lru_cache(None)
def pairings(start, stop):
    # Noncrossing matchings in cyclic perimeter order.
    if start == stop:
        return ((),)
    return tuple(((start, j),) + a + b
                 for j in range(start + 1, stop, 2)
                 for a in pairings(start + 1, j)
                 for b in pairings(j + 1, stop))


def through(components, mid):
    return len(set(components[:mid]) & set(components[mid:]))


def strip_diagrams():
    # Top tips run left to right, bottom tips run right to left.
    # No floating point or substitution at a generic loop parameter.
    checked = marked = 0
    for n in range(1, 5):
        mid, total = 2 * n, 4 * n
        free = tuple((i, i + 1) for i in range(0, mid, 2))
        wired = ((0, mid - 1),) + tuple((i, i + 1) for i in range(1, mid - 1, 2))

        def bottom(cap):
            return tuple((total - 1 - j, total - 1 - i) for i, j in cap)

        def comp(edges):
            return clusters(total, edges)

        for d in pairings(0, total):
            checked += 1
            ff = d + free + bottom(free)
            parts = comp(ff)
            base = len(set(parts))
            r = through(parts, mid)
            top = [i for i, j in d if i < mid <= j]
            bot = [j for i, j in d if i < mid <= j]
            assert len(top) == 2 * r
            assert top == sorted(top) and bot == sorted(bot, reverse=True)
            # For every allowed number of defects there is a surviving entry.
            same_end = tuple((i, j) for i, j in d if i >= mid or j < mid)
            for a in range(0, 2 * r + 1, 2):
                caps = same_end + tuple(zip(top[a::2], top[a + 1::2]))
                caps += tuple(zip(bot[a::2], bot[a + 1::2]))
                # Count only open tips. A closed loop can visit both end caps.
                c = comp(d + caps)
                assert len({c[i] for i in top[:a]} & {c[j] for j in bot[:a]}) == a

            merge = {}
            for i, j in product(range(2), repeat=2):
                cap = (free, wired)[i] + bottom((free, wired)[j])
                loops = len(set(comp(d + cap)))
                merge[i, j] = len(set(comp(ff + cap))) - base
                assert loops - base == (i + j) * (n - 1) + 2 * merge[i, j]
            assert merge[1, 1] - merge[0, 1] - merge[1, 0] == max(0, r - 1)
            # Open a selection of marked pairs. If they run in distinct
            # corresponding clusters, all defects survive the projection.
            for m in range(1, n + 1):
                for sites in combinations(range(n), m):
                    if len({parts[2 * i] for i in sites}) < m:
                        continue
                    if not all(parts[2 * i] == parts[total - 1 - 2 * i] for i in sites):
                        continue
                    cap = tuple(free[i] for i in range(n) if i not in sites)
                    opened = comp(d + cap + bottom(cap))
                    ends = [2 * i + b for i in sites for b in (0, 1)]
                    first = {opened[i] for i in ends}
                    last = {opened[total - 1 - i] for i in ends}
                    assert first == last and len(first) == 2 * m
                    assert len(set(opened)) == base + m
                    marked += 1
    assert checked == 1578 and marked > 100
    print(f"Strip: {checked} planar diagrams, {marked} surviving marked tests.")


def cylinder():
    # Independent construction by composing elementary cup-caps, then
    # closing time. The graph on the primal lines has Euler characteristic
    # cuts - bridges; it has no contribution from open tips.
    count = 0
    for n in (2, 3):
        for m in range(1, 5):
            for word in product(range(2 * n - 1), repeat=m):
                count += 1
                paths, graph = [], []
                for t, i in enumerate(word):
                    u, v = t * n, ((t + 1) % m) * n
                    paths.extend((2 * u + l, 2 * v + l)
                                 for l in range(2 * n) if l not in (i, i + 1))
                    paths.extend(((2 * u + i, 2 * u + i + 1),
                                  (2 * v + i, 2 * v + i + 1)))
                    graph.extend((u + j, v + j) for j in range(n) if i != 2 * j)
                    if i % 2:
                        graph.append((u + i // 2, u + i // 2 + 1))
                loops = len(set(clusters(2 * m * n, paths)))
                k = len(set(clusters(m * n, graph)))
                cuts = sum(i % 2 == 0 for i in word)
                assert loops - m == 2 * (k - cuts)
    # With two strands at level 3 the plain Hilbert trace of the identity
    # counts two labels. Closing the lines instead gives delta squared.
    assert simplify(((1 + sqrt(5)) / 2)**2 - 2).is_positive
    print(f"Cylinder: {count} ordered event words. The plain trace fails at level 3.")


def bit_changes():
    # One symmetric discrete strip with five primal columns, a layer
    # of bridges and two layers of vertical segments. At q=2 add unit
    # odds for bridges and cut odds 1/q. Use cells (0,1) and (3,4).
    n = 5
    bits = list(product((0, 1), repeat=2))
    z = {(u, v): 0 for u in bits for v in bits}
    vertical = [(j, j + n) for j in range(2 * n)]
    horizontal = [(j, j + 1) for j in range(n, 2 * n - 1)]
    for use in product((0, 1), repeat=len(vertical + horizontal)):
        edges = [e for e, on in zip(vertical + horizontal, use) if on]
        # Scale away the common power of the denominator.
        c = clusters(3 * n, edges)
        for u, v in z:
            p = list(c)
            for on, a in zip(u + v, (0, n - 2, 2 * n, 3 * n - 2)):
                if on and p[a] != p[a + 1]:
                    x, y = p[a], p[a + 1]
                    p = [x if b == y else b for b in p]
            z[u, v] += 2**(len(set(p)) + sum(use[:2 * n]))

    def switched(u, i):
        return u[:i] + (1,) + u[i + 1:]

    facing, other = [], []
    for (u, v), value in z.items():
        assert value == z[v, u]
        for i, j in product((0, 1), repeat=2):
            if u[i] or v[j]:
                continue
            x, y = switched(u, i), switched(v, j)
            r = Fraction(z[x, y] * value, z[x, v] * z[u, y])
            assert r >= 1
            (facing if i == j else other).append(r)
    factor = min(facing) / max(other)
    assert factor > 1
    for (u, v), value in z.items():
        diff = sum(i != j for i, j in zip(u, v))
        assert value**2 * factor**diff <= z[u, u] * z[v, v]
    print("Boundary choices: all mixed differences and all 16 normalized overlaps pass.")


def run():
    tlj_open()
    tlj_order()
    strip_diagrams()
    cylinder()
    bit_changes()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    run()
