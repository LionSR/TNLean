"""Exact periodic-height transfer checks. No fitted eigenvalues or cutoffs."""

from functools import lru_cache
from itertools import product
from math import prod

from sympy import Integer, binomial, diag, expand, eye, simplify, sqrt, zeros


def walks(k, size):
    frontier = [(j,) for j in range(k + 1)]
    for _ in range(size - 1):
        frontier = [(*p, j) for p in frontier
                    for j in (p[-1] - 1, p[-1] + 1) if 0 <= j <= k]
    return [p for p in frontier if abs(p[0] - p[-1]) == 1]


def zero(matrix):
    return all(expand(x) == 0 for x in matrix)


def row_identities(k, delta, size):
    weights = [Integer(1), delta]
    for _ in range(k - 1):
        weights.append(expand(delta * weights[-1] - weights[-2]))
    q = expand(delta**2)
    assert expand(delta * weights[-1] - weights[-2]) == 0

    @lru_cache(None)
    def turn(a, b):
        return simplify(weights[b] / (delta * weights[a]))

    paths = walks(k, size)
    pos = {x: j for j, x in enumerate(paths)}
    n = len(paths)
    gram = diag(*(expand(prod(weights[b] for b in x)) for x in paths))
    shift = zeros(n)
    e = [zeros(n) for _ in range(size)]
    # Coefficients of T(1,z/delta) and delta^size T(-z/delta,1+z).
    t = [zeros(n) for _ in range(size + 1)]
    s = [zeros(n) for _ in range(size + 1)]
    for j, x in enumerate(paths):
        shift[pos[x[1:] + x[:1]], j] = 1
        for i in range(size):
            a, b, c = x[i - 1], x[i], x[(i + 1) % size]
            if a == c:
                for d in (a - 1, a + 1):
                    if 0 <= d <= k:
                        e[i][pos[(*x[:i], d, *x[i + 1:])], j] = turn(a, b)
        for l, y in enumerate(paths):
            if any(abs(a - b) != 1 for a, b in zip(x, y)):
                continue
            for coeffs, second in ((t, False), (s, True)):
                poly = [Integer(1)]
                for i in range(size):
                    a, b, c, d = x[i - 1], x[i], y[i], y[i - 1]
                    z0 = int(b == d)
                    z1 = turn(a, b) if a == c else 0
                    if second:
                        z0, z1 = q * z1, q * z1 - z0
                    poly = [expand(z0 * u + z1 * v)
                            for u, v in zip(poly + [0], [0] + poly)]
                for h, value in enumerate(poly):
                    coeffs[h][l, j] = value

    def comm(a, b):
        return a * b - b * a

    assert t[0] == shift and shift * shift.T == eye(n)
    total = sum(e, zeros(n))
    current = sum((comm(e[i - 1], e[i]) for i in range(size)), zeros(n))
    assert zero(current) == ((k, size) == (2, 4))
    assert zero(comm(total, current))
    assert zero(t[1] * shift.T - total)
    # The log second derivative in z has commutator part and -sum e_i^2.
    assert zero(2 * t[2] * shift.T - total**2 - current + total)
    for i in range(size + 1):
        assert zero(q**i * t[i].T * gram - q**(size // 2) * gram * t[size - i])
        for j in range(i):
            assert zero(comm(t[i], t[j]))
    # The entire complementary row starts at order size, not at order one.
    for i in range(size + 1):
        product_i = sum((s[i - j] * t[j] for j in range(i + 1)), zeros(n))
        remainder = product_i - q**(size // 2) * binomial(size, i) * eye(n)
        assert zero(remainder) == (i < size)
    return n, torus_trace(k, q, e)


def winding(size, edges):
    # Component homology from the difference between two lifts of a
    # vertex. An essential annular component has rank one. A component
    # with two independent windings has genus one in the ambient torus.
    graph = [[] for _ in range(size)]
    for a, b, x, t in edges:
        graph[a].append((b, x, t))
        graph[b].append((a, -x, -t))
    seen = {}
    ranks = []
    for a in range(size):
        if a in seen:
            continue
        seen[a] = (0, 0)
        queue = [a]
        cycles = []
        for v in queue:
            for b, x, t in graph[v]:
                p, q = seen[v][0] + x, seen[v][1] + t
                if b not in seen:
                    seen[b] = p, q
                    queue.append(b)
                elif seen[b] != (p, q):
                    cycles.append((p - seen[b][0], q - seen[b][1]))
        if cycles:
            x, t = cycles[0]
            ranks.append(2 if any(x * b != t * a for a, b in cycles) else 1)
        else:
            ranks.append(0)
    return ranks


@lru_cache(None)
def torus_graph(width, word):
    n = width // 2
    levels = len(word)
    strands, primal = [], []
    cuts = 0
    for t, i in enumerate(word):
        u = (t + 1) % levels
        for x in range(width):
            if x not in ((i - 1) % width, i):
                strands.append((t * width + x, u * width + x, 0, 1))
        for v in (t, u):
            strands.append((v * width + (i - 1) % width, v * width + i, 1, 0))
        for x in range(n):
            if i != 2 * x + 1:
                primal.append((t * n + x, u * n + x, 0, 1))
        if i % 2:
            cuts += 1
        else:
            j = i // 2
            primal.append((t * n + (j - 1) % n, t * n + j, 1, 0))
    loops = winding(width * levels, strands)
    clusters = winding(n * levels, primal)
    genus = clusters.count(2)
    essential = loops.count(1)
    assert genus <= 1 and essential % 2 == 0 and 2 not in loops
    assert len(loops) == 2 * len(clusters) + levels - 2 * cuts - 2 * genus
    return len(clusters) - cuts - genus, essential


def torus_trace(k, q, e):
    n = len(e)
    adjacency = zeros(k + 1)
    for i in range(k):
        adjacency[i, i + 1] = adjacency[i + 1, i] = 1

    @lru_cache(None)
    def weight(exponent, essential):
        z = exponent - essential // 2
        r = simplify(1 / q) if z < 0 else q
        return expand(r**abs(z) * (adjacency**essential).trace())

    @lru_cache(None)
    def trace(word):
        start = e[word[0]]
        for i in word[1:]:
            start = start * e[i]
        return expand(start.trace())

    count = 0
    for length in (1, 2, 3):
        for word in product(range(n), repeat=length):
            # Cyclicity and strand translation of the periodic trace.
            normal = min(tuple((j - word[i]) % n for j in word[i:] + word[:i])
                         for i in range(length))
            assert trace(normal) == weight(*torus_graph(n, word))
            count += 1
    return count


def run():
    results = [row_identities(k, d, n)
             for k, d in [(2, sqrt(2)), (3, (1 + sqrt(5)) / 2), (4, sqrt(3))]
             for n in [4, 6]]
    sizes, counts = zip(*results)
    print(f"Torus: {sum(counts)} traces agree with winding and genus corrections.")
    print(f"Periodic rows: shifts, crossing, commutation, current and inversion on {sizes} paths.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    run()
