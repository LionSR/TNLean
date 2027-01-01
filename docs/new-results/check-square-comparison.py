"""Finite checks for torus-square-comparison.md, using only Python 3."""

from fractions import Fraction
from itertools import product


def plus_probability(neighbours):
    """Conditional probability of +1 at t = 1/8 given the four neighbours."""
    k = neighbours.count(1)
    plus = 9**k * 7 ** (4 - k)
    minus = 7**k * 9 ** (4 - k)
    return Fraction(plus, plus + minus)


def coupling():
    """Resampling sensitivities for every possible three remaining neighbours."""
    changes = set()
    for other in product((-1, 1), repeat=3):
        change = plus_probability((1,) + other) - plus_probability((-1,) + other)
        assert 0 < change <= Fraction(1, 8)
        changes.add(change)
    assert 1 - 4 * max(changes) >= Fraction(1, 2)
    return changes


def correlation(side):
    """Enumerate the coherent Ising state's nearest-neighbour expectation."""
    def site(x, y):
        return (x % side) + side * (y % side)

    edges = [(site(x, y), site(x + i, y + j))
             for x, y in product(range(side), repeat=2)
             for i, j in [(1, 0), (0, 1)]]
    total = pair = 0
    for bits in range(1 << (side**2)):
        different = sum(((bits >> a) ^ (bits >> b)) & 1 for a, b in edges)
        weight = 7**different * 9 ** (len(edges) - different)
        total += weight
        pair += weight if (bits & 1) == ((bits >> 1) & 1) else -weight
    return Fraction(pair, total)


def check_joins(k, n, reducing):
    """Compare oriented nearest neighbours on both sides of each join."""
    def part(x):
        # Round the cuts of a motif of length n. In order they start A, B, C, D.
        return (4 * x) // n

    def old_next(i, x):
        if x + 1 < n:
            return i, x + 1
        return ((i + 1) % k if reducing else i), 0

    def permuted_source(i, x):
        step = -1 if reducing else 1
        return ((i + step) % k if part(x) == 0 else i), x

    def target_next(i, x):
        # The only change to the old graph is the edge at the A to B cut.
        if part(x) == 0 and part(x + 1) == 1:
            return (i + (-1 if reducing else 1)) % k, x + 1
        return old_next(i, x)

    unvisited = set(product(range(k), range(n)))
    lengths = []
    while unvisited:
        a = current = next(iter(unvisited))
        length = 0
        while True:
            unvisited.remove(current)
            length += 1
            nxt = target_next(*current)
            ends = {part(current[1]), part(nxt[1])}
            if 1 not in ends:
                assert old_next(*current) == nxt
            if 3 not in ends:
                assert old_next(*permuted_source(*current)) == permuted_source(*nxt)
            current = nxt
            if current == a:
                break
        lengths.append(length)
    assert lengths == ([n] * k if reducing else [n * k])
    return k * n


def check_wedges(h):
    """Check both conditional-information shields, even for the final cell."""
    width, height = 8 * h, 4 * h
    tip = width // 2
    y0, y1 = h // 2, height - 1 - h // 2
    marks = [(tip, 0), (tip, height - 1)] + list(product([0, width - 1], [y0, y1]))
    count = 0
    for left, right in product((False, True), repeat=2):
        for x, y in product(range(width), range(height)):
            b = min(h // 2, abs(x - tip))
            if not b <= y < height - b:
                continue
            a, c = x, width - 1 - x
            depth = min(h // 8, y - y0, y1 - y)
            if (left and a < depth) or (right and c < depth):
                # A box straddling the processed side is inside the retained band.
                edge = min(a, c)
                assert edge < h // 4 and y0 <= y <= y1
                distance = min(h // 4 - edge, y - y0 + 1, y1 - y + 1)
            else:
                distance = min(y + 1, height - y, a + 1 + (0 if left else h // 4),
                               c + 1 + (0 if right else h // 4))
            radius = min(max(abs(x - u), abs(y - v)) for u, v in marks)
            assert distance > 0 and radius <= 128 * distance
            count += 1
    return count


def check_clocks(b, side):
    """Check every cyclic word, including all rotations of every placement."""
    words = set()

    def extend(word):
        choices = [0] if word[-1] == b else [word[-1] + 1]
        if word[-1] == b - 1:
            choices.append(0)
        if len(word) == side:
            if word[0] in choices:
                words.add(word)
        else:
            for x in choices:
                extend(word + (x,))

    for start in range(b + 1):
        extend((start,))
    zeros = {tuple(i for i, x in enumerate(w) if x == 0) for w in words}
    assert len(zeros) == len(words)
    least = side % b
    assert min(w.count(b) for w in words) == least
    excess = sum(Fraction(1, 4 ** (side * (w.count(b) - least))) for w in words
                 if w.count(b) > least)
    assert excess <= Fraction(b + 1, 2**side)
    for w in words:
        k = w.count(b)
        assert all(w.count(x) == (side - k) // b for x in range(b))
        assert (b + 1) * w.count(0) >= side
    return len(words)


def main():
    print("Single-neighbour changes", sorted(coupling()))
    c3, c4 = correlation(3), correlation(4)
    assert c3 > c4 > Fraction(1, 8)
    print("Pair correlations on sides 3 and 4", c3, c4)
    joins = sum(check_joins(k, n, down) for k in range(2, 9) for n in range(13, 112)
                for down in [False, True])
    print(f"Checked both seam descriptions on {joins} edges")
    sites = sum(check_wedges(h) for h in [8, 9, 15, 16, 17, 32, 64])
    print(f"Checked the two wedge shields at {sites} retained sites")
    words = sum(check_clocks(b, side) for b in range(3, 7)
                for side in range(b * (b - 1), b * (b + 1) + 1))
    print(f"Checked zero sets, phase frequencies and weights of {words} cyclic words")


if __name__ == "__main__":
    main()
