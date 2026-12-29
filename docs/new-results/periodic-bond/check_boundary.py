"""Exact, independent implementation of the finite-length uniform-boundary proof.

Only the Python standard library is required. The target state is a dictionary of
nonzero words. Check every word on the support, then use a doubled contraction
to exclude any spurious word, without enumerating all d**N configurations.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

from check_excitations import choices, clock, insertion, matrix, multiply, traces


def axpy(x, c, y):
    """Replace x by x + c*y, preserving sparse storage."""
    for key, value in y.items():
        x[key] = x.get(key, 0) + c * value
        if not x[key]:
            del x[key]


class Basis:
    """Sparse row echelon form with coordinates in the original chosen rows."""

    def __init__(self, rows):
        self.rows = {}
        self.pivots = {}
        for key, vector in rows.items():
            y, coeff = self.reduce(vector)
            if y:
                self.rows[key] = vector
                pivot = min(y)
                scale = Fraction(1, y[pivot])
                row, origin = {}, {key: scale}
                axpy(row, scale, y)
                axpy(origin, -scale, coeff)
                self.pivots[pivot] = (row, origin)

    def __len__(self):
        return len(self.rows)

    def reduce(self, vector):
        y, coeff = dict(vector), {}
        while y and min(y) in self.pivots:
            pivot = min(y)
            c = y[pivot]
            row, origin = self.pivots[pivot]
            axpy(y, -c, row)
            axpy(coeff, c, origin)
        return y, coeff

    def coordinates(self, vector):
        residual, coeff = self.reduce(vector)
        assert not residual
        rebuilt = {}
        for key, c in coeff.items():
            axpy(rebuilt, c, self.rows[key])
        assert rebuilt == vector
        return coeff


def prefixes(state, k, initial=()):
    rows = defaultdict(dict)
    for word, value in sorted(state.items()):
        if len(word) >= k and word[:len(initial)] == initial:
            rows[word[:k]][word[k:]] = value
    return Basis(rows)


def row_shift(row, letter):
    return {v[1:]: a for v, a in row.items() if v[:1] == (letter,)}


def end_shift(row, u):
    return {v[:-len(u)]: a for v, a in row.items() if v[-len(u):] == u}


def return_spaces(state, k, b):
    """Find a repeated window, then a pair of equal nested row spaces."""
    windows = [b[i:i+k*k] for i in range(k+1)]
    a, j = next((a, j) for a, j in combinations(range(k+1), 2) if windows[a] == windows[j])
    x, v, p = b[:a], b[a:], j-a
    u = v[:p]
    assert v[:(k+1)*p] == u * (k+1)
    end = len(v) + p
    chain = [prefixes(state, end, u*m) for m in range(k+2)]
    m = next(i for i in range(k+1) if len(chain[i]) == len(chain[i+1]))
    spaces = [prefixes(state, len(v)+i, u*m) for i in range(p)]
    shifted = Basis({key: end_shift(row, u) for key, row in spaces[0].rows.items()})
    assert len(shifted) == len(chain[m])
    for row in chain[m].rows.values():
        shifted.coordinates(row)
    return x, u, spaces, shifted


def realize(state, alphabet, k):
    """Construct literal left and right boundaries and one matrix per letter."""
    n = len(next(iter(state)))
    assert all(len(w) == n and state.get(w[1:] + w[:1]) == c for w, c in state.items())
    h = min(k*k+k, n+1)
    chain = [prefixes(state, j) for j in range(h+1)]
    assert max(len(prefixes(state, j)) for j in range(min(h+k, n)+1)) == k
    letters = {a: {} for a in alphabet}
    left, right = {(0, ()): 1}, {}
    transitions = {}
    witnesses = []
    dimension = sum(len(U) for U in chain[:-1])
    if n < h:
        # With all cuts available the ordinary prefix representation suffices.
        for z, row in chain[n].rows.items():
            right[n, z] = row.get((), 0)
    for b in chain[-1].rows:
        x, u, spaces, lifted = return_spaces(state, k, b)
        p = len(u)
        q, rem = divmod(n-h, p)
        dimension += sum(map(len, spaces))
        witnesses.append((len(x), p, len(spaces[0]) - len(lifted)))
        start_row = {w[len(b):] + x: c for w, c in state.items() if w[:len(b)] == b}
        # Before reading the remaining letters rotate the initial x to the end.
        v = b[len(x):]
        initial = {w[len(v):]: c for w, c in state.items() if w[:len(v)] == v}
        retained = {w: c for w, c in initial.items() if not x or w[-len(x):] == x}
        assert retained == start_row
        transitions[b] = {(b, 0, z): c for z, c in spaces[0].coordinates(initial).items()}
        for j, U in enumerate(spaces):
            nxt = spaces[j+1] if j+1 < p else lifted
            for z, row in U.rows.items():
                source = (b, j, z)
                if j == rem:
                    right[source] = row.get(x + u*q, 0)
                for a in alphabet:
                    path = nxt.coordinates(row_shift(row, a))
                    letters[a][source] = {(b, (j+1) % p, y): c for y, c in path.items()}
    for j, U in enumerate(chain[:-1]):
        for z, row in U.rows.items():
            for a in alphabet:
                path = chain[j+1].coordinates(row_shift(row, a))
                result = {}
                for y, c in path.items():
                    axpy(result, c, transitions[y] if j+1 == h else {(j+1, y): 1})
                letters[a][j, z] = result
    assert dimension <= 2*k**3+k**2
    return left, letters, right, dimension, witnesses


def certify(state, alphabet, k):
    n = len(next(iter(state)))
    left, letters, right, dimension, witnesses = realize(state, alphabet, k)
    for w, target in state.items():
        x = left
        for a in w:
            y = {}
            for i, c in x.items():
                axpy(y, c, letters[a][i])
            x = y
        assert sum(c * right.get(i, 0) for i, c in x.items()) == target
    # For rational amplitudes the sum of the squared coefficients is the norm squared.
    gram = {(i, j): a*b for i, a in left.items() for j, b in left.items()}
    for _ in range(n):
        nxt = defaultdict(Fraction)
        for (i, j), c in gram.items():
            for T in letters.values():
                for a, u in T[i].items():
                    for b, v in T[j].items():
                        nxt[a, b] += c*u*v
        gram = {pair: c for pair, c in nxt.items() if c}
    norm = sum(c * right.get(i, 0) * right.get(j, 0) for (i, j), c in gram.items())
    assert norm == sum(c*c for c in state.values())
    print(f"N={n}, K={k}, dim={dimension}, support={len(state)}, norm²={norm}, "
          f"(offset, period, kernel)={witnesses}")
    return witnesses


def dicke(n, r):
    return {tuple(int(i not in s) for i in range(n)): Fraction(-3, 5)
            for s in combinations(range(n), r)}


def alternating(n):
    """Vacuum and one excitation over the two translates of a staggered background."""
    state = {}
    for parity in range(2):
        w = tuple((i+parity) % 2 for i in range(n))
        state[w] = Fraction(-1, 3)
        for i in range(parity, n, 2):
            state[w[:i] + (2,) + w[i+1:]] = 2
    return state


def close_and_check(state, alphabet, k):
    """Close the constructed boundary, then read every amplitude by an ordinary trace."""
    n = len(next(iter(state)))
    left, letters, right, d, witnesses = realize(state, alphabet, k)
    ix = {v: i for i, v in enumerate(letters[0])}
    assert len(ix) == d and all(set(row) == set(ix) for row in letters.values())
    a = [matrix(d, ((ix[i], ix[j], c) for i, row in t.items() for j, c in row.items()))
         for t in letters.values()]
    c = matrix(d, ((ix[i], ix[j], u*v*Fraction(1, n))
                   for i, u in right.items() for j, v in left.items()))
    w = clock(*min(choices(n), key=max))
    tensor = insertion(w, a, [multiply(c, letter) for letter in a])
    count = 0
    for word, value in traces(tensor, n):
        assert value == state.get(word, 0)
        count += 1
    assert count == len(alphabet)**n
    print(f"N={n}, K={k}, uniform size {d}, periodic size {len(tensor[0])}, "
          f"all {count} amplitudes exact, {len(witnesses)} returns.")


def test_reconstruction():
    for n in range(1, 8):
        # Give each binary necklace a signed rational amplitude.
        state = {}
        for w in product(range(2), repeat=n):
            canonical = min(w[s:] + w[:s] for s in range(n))
            z = (sum(x*(i+2)**2 for i, x in enumerate(canonical)) + 1) % 11 - 5
            if z:
                state[w] = Fraction(z, 7)
        k = max(len(prefixes(state, j)) for j in range(n+1))
        close_and_check(state, range(2), k)
    # Here n exceeds k^2+k, so the cyclic return, including non-injective
    # lifting, is exercised before the clock closes the boundary.
    close_and_check(dicke(7, 1), range(2), 2)
    close_and_check(dicke(9, 1), range(2), 2)
    w = (0, 0, 1) * 5
    period_three = {w[t:] + w[:t]: Fraction(-2, 3) for t in range(3)}
    assert all(p == 3 and kernel == 2 for _, p, kernel in certify(period_three, range(2), 3))
    close_and_check(period_three, range(2), 3)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    test_reconstruction()
    data = []
    for n, r in [(6, 1), (7, 1), (25, 1), (13, 2), (27, 2), (34, 3)]:
        data.extend(certify(dicke(n, r), range(2), r+1))
    for n in (20, 22, 44):
        data.extend(certify(alternating(n), range(3), 4))
    assert max(t[0] for t in data) > 0
    assert max(t[1] for t in data) >= 2
    assert max(t[2] for t in data) > 0


if __name__ == "__main__":
    main()
