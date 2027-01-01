"""Exact controls for the charged swap. Run with Python 3 and SymPy."""

from functools import lru_cache
from itertools import product

from sympy import I, Matrix, QQ, Rational, diag, eye, kronecker_product, sqrt, zeros


def registers():
    # A nonsymmetric subadditive cost on Z/5, and all characters.
    e = (0, 2, 3, 2, 1)
    g = range(len(e))
    assert all(e[(x + y) % 5] <= e[x] + e[y] for x, y in product(g, repeat=2))
    for length in range(1, 6):
        for a in g:
            costs = (sum(e[x] for x in w) for w in product(g, repeat=length)
                     if sum(w) % 5 == a)
            assert min(costs) == e[a]
    local = {a for a in g if all((a * k) % 5 == 0 for k in g)}
    assert local == {0}
    # A rational point of the circle which is not a root of unity.
    # For a root of unity its rational 2*cos would be an integer.
    z = (3 + 4 * I) / 5
    b = Matrix([[0, 1], [0, 0]])
    n = b.H * b
    assert b.H * (b.H * b - b * b.H) == -b.H
    for length in range(3, 6):
        lowers = [kronecker_product(eye(2**j), b, eye(2**(length-1-j)))
                  for j in range(length)]
        h = zeros(2**length)
        for j, left in enumerate(lowers):
            right = lowers[(j+1) % length]
            t = left - z * right
            h += (t.H * t).expand()
        assert h.rank() == 2**length-1
        assert h[:, 0] == zeros(2**length, 1)
    # Compare two chains with the same grading on four states per cell.
    assert sorted(((x+y) % 2) for x, y in product(range(2), repeat=2)) == [0, 0, 1, 1]
    assert n + b * b.H == eye(2)
    print("Charge register: 25 minima, twist selection and 3 ring kernels.")


def swaps():
    # Two-copy test of the parity identity, evaluated by contractions.
    # Each nonzero vector coefficient is one before normalization.
    for states, expected in [([(0, 0, 0)], 0),
                             ([(i, m, 4*i+m) for i, m in product(range(2), range(4))],
                              Rational(1, 8))]:
        psi = set(states)
        count = sum(1 for (i, m, j), (h, r, k) in product(states, repeat=2)
                    if i != h and (h, m, k) in psi and (i, r, j) in psi)
        grams = []
        for i in range(2):
            v = Matrix(4, 8, lambda m, j: int((i, m, j) in psi))
            grams.append(v * v.H / len(psi))
        a, b = grams
        assert Rational(count, len(psi)**2) == expected
        assert ((a+b)**2 - (a-b)**2).trace()/2 == expected
    # Rectangular complex entries. Directly contract two exterior spaces
    # of unequal sizes. Accidental transposition must change the test.
    f = Matrix([[1, I], [1-I, -1], [2*I, 1+I]])
    x = [Matrix(2, 2, lambda a, h: 1+i+a*h+I*(a+2*h-i)) for i in range(3)]
    y = [Matrix(3, 3, lambda b, l: j+b*l+I*(l-2*b*j+1)) for j in range(2)]
    rho = sum((v * v.H for v in x), zeros(2)).expand()
    sigma = sum((v * v.H for v in y), zeros(3)).expand()
    val = 0
    for v, w in product(x, y):
        for h, l in product(range(2), range(3)):
            amp = sum(w[b, l].conjugate() * f[b, a] * v[a, h]
                      for b, a in product(range(3), range(2)))
            val += amp * amp.conjugate()
    assert val.expand() == (sigma*f*rho*f.H).trace().expand()
    assert val.expand() != (sigma*f*rho.T*f.H).trace().expand()
    print("Two copies: parity 0 and 1/8, rectangular complex contraction.")


def affinity():
    # Two positive matrices in different dimensions. Give their
    # eigenvectors explicitly, without floating point diagonalization.
    def sample(w, vector, roots):
        z = Matrix(vector)
        unit = (eye(2*w) - 2*z*z.H / (z.H*z)[0].expand()).expand()
        assert (unit.H*unit).expand() == eye(2*w)
        root = (unit*diag(*roots)*unit.H/8).expand()
        # A basis with p_v=1/4, not necessarily diagonal on V. That
        # assumption enters only in the likelihood estimate (3).
        def cap(l):
            return sum((unit[v*w:(v+1)*w, i]*unit[v*w:(v+1)*w, i].H
                        * Rational(a*a, 64)
                        for i, a in enumerate(roots) for v in range(2)
                        if Rational(a*a, 64) <= l/4), zeros(w)).expand()
        return root, cap

    a, ga = sample(2, [1, 1+I, -I, 2], [3, 1, 0, 2])
    b, gb = sample(3, [I, -1, 1+I, 1, 1-I, 2], [0, 1, 3, 0, 2, 1])
    f = Matrix([[1, I], [1-I, -1], [I, 1]]) / 3
    assert (eye(2)-f.H*f).expand().is_positive_definite
    # X has swapped interior indices and unswapped buffer indices.
    x = zeros(24)
    for i, j, u, v, h, k in product(range(2), range(2), range(2), range(3),
                                    range(3), range(2)):
        x[(3*j+h)*4+2*i+k, (2*i+u)*6+3*j+v] = f[h, u]*f[v, k].conjugate()
    m = (kronecker_product(b, a)*x).expand()
    n = (kronecker_product(a, b)*x.H).expand()
    q = sum(m[i, j]*n[j, i] for i, j in product(range(24), repeat=2)).expand()
    def block(y, i, j):
        w = y.rows//2
        return y[w*i:w*(i+1), w*j:w*(j+1)]
    result = 0
    for i, k, j, l in product(range(2), repeat=4):
        z = (block(b, l, j)*f*block(a, i, k)*f.H).trace().expand()
        result += z*z.conjugate()
    assert result.expand() == q and q > 0
    assert (ga(1)*ga(Rational(1, 16)) - ga(Rational(1, 16))*ga(1)).expand() != zeros(2)
    for level in (1, Rational(1, 4), Rational(1, 16)):
        t = (gb(level)*f*ga(level)*f.H).trace().expand()
        assert t > 0 and t*t <= level*level*q
    print("Optimized swap: 24-dimensional singular, complex test and three spectral cuts.")


def fibonacci():
    # 0 denotes the unit, 1 the Fibonacci simple. Exact in a degree-8 field.
    golden = (1+sqrt(5))/2
    s = sqrt(golden-1)
    q = (golden + I*sqrt(4-golden**2))/2
    field = QQ.algebraic_field(s, q)
    s, q = map(field.from_sympy, (s, q))
    one, zero = field.one, field.zero
    assert s**4+s**2 == one and q**5 == -one and q+q**9 == one/s**2
    dim = (one, one/s**2)
    root = (one, one/s)
    both = (0, 1)

    def fuse(x, y):
        return both if x == y == 1 else (x+y,)

    @lru_cache(None)
    def assoc(x, y, z, d, left, right):
        if left not in fuse(x, y) or right not in fuse(y, z):
            return zero
        if d not in fuse(left, z) or d not in fuse(x, right):
            return zero
        if x == y == z == d == 1:
            return ((s*s, s), (s, -s*s))[left][right]
        return one

    @lru_cache(None)
    def cross(left, right, t, u, d, sign):
        # ((left tau)_t right)_d -> ((left right)_u tau)_d
        def braid(m):
            return q**((sign * (-4 if m == 0 else 3)) % 10) if right else one
        return sum((assoc(left, 1, right, d, t, m)*braid(m)
                    * assoc(left, right, 1, d, u, m) for m in fuse(1, right)), zero)

    @lru_cache(None)
    def basis(p, a, r, d):
        return tuple(t for t in fuse(p, a) if d in fuse(t, r))

    @lru_cache(None)
    def channel(p, r, a, b, d, e, l, t, sign):
        # Insert tau on the middle object, then transport it across r.
        return assoc(p, b, 1, t, l, a)*cross(l, r, t, e, d, sign)

    bad_sharp = count = 0
    for p, r, a, b, d in product(both, repeat=5):
        if a not in fuse(b, 1):
            continue
        src = basis(p, a, r, d)
        for t, h in product(src, repeat=2):
            norm = zero
            for e in fuse(d, 1):
                for l in basis(p, b, r, e):
                    z = channel(p, r, a, b, d, e, l, t, -1)
                    w = channel(p, r, b, a, e, d, t, l, 1)
                    assert root[a]*root[e]*w == root[b]*root[d]*z
                    if t == h and w != z:
                        bad_sharp += 1
                    norm += z*channel(p, r, a, b, d, e, l, h, 1)
                    count += 1
            assert norm == (one if t == h else zero)
    assert bad_sharp > 0
    print(f"Fibonacci: {count} exact charged map entries and their reversed coordinates.")

    # Weighted frame identity at both ends. The reverse computation
    # uses the forward entries before normalizing the reverse bases.
    checks = 0
    for p, r, b, e in product(both, repeat=4):
        for l, k in product(basis(p, b, r, e), repeat=2):
            result = zero
            for a, d in product(fuse(b, 1), fuse(e, 1)):
                alpha = dim[b]/(dim[a]*dim[1])
                w = dim[a]*dim[d]/(dim[b]*dim[e])
                for t in basis(p, a, r, d):
                    result += (alpha*w*channel(p, r, a, b, d, e, l, t, 1)
                               * channel(p, r, a, b, d, e, k, t, -1))
            assert result == (one if l == k else zero)
            checks += 1
    print(f"Fibonacci: {checks} weighted incoming channel identities.")

    def block(p, r):
        return [(a, d, t) for a, d in product(both, repeat=2)
                for t in basis(p, a, r, d)]

    @lru_cache(None)
    def line(p, r, pp, rr, a, d, t, u, sign):
        # Emit one tau at p, cross a, and absorb into r.
        if p not in fuse(pp, 1) or rr not in fuse(1, r):
            return zero
        return cross(pp, a, p, u, t, sign)*assoc(u, 1, r, d, t, rr)

    # All matrix entries on the two buffers with one copy of each label.
    unweighted = rank = 0
    for p, r, pp, rr in product(both, repeat=4):
        domain = [(a, d, t, u) for a, d, t in block(p, r)
                  for u in basis(pp, a, rr, d)]
        rows = []
        if p == pp and r == rr:
            rows.append([one if t == u else zero for a, d, t, u in domain])
        for sign in (-1, 1):
            rows.append([line(p, r, pp, rr, *item, sign) for item in domain])
        # Opposite braidings compose to the nontrivial simple (tau,tau)
        # in the center, even though its underlying object contains 0.
        for l, h in product(both, repeat=2):
            rows.append([sum((line(p, r, l, h, a, d, t, v, 1)
                              * line(l, h, pp, rr, a, d, v, u, -1)
                              for v in basis(l, a, h, d)), zero)
                         for a, d, t, u in domain])
        if p == pp and r == rr:
            for i, row in enumerate(rows):
                trace = sum((x*dim[a]*dim[d] for x, (a, d, t, u)
                             in zip(row, domain, strict=True) if t == u), zero)
                assert trace == ((one+dim[1]**2)*dim[p]*dim[r] if i == 0 else zero)
                if i and sum((x for x, (_, _, t, u) in zip(row, domain, strict=True)
                              if t == u), zero) != zero:
                    unweighted += 1
        pivots = {}
        for row in rows:
            for i in range(len(domain)):
                if row[i] == zero:
                    continue
                if i not in pivots:
                    pivots[i] = [v/row[i] for v in row]
                    break
                row = [x-row[i]*y for x, y in zip(row, pivots[i], strict=True)]
        assert len(pivots) == len(domain)
        rank += len(pivots)
    assert rank == 47 and unweighted > 0
    print(f"Fibonacci: two-buffer rank {rank}, all nontrivial lines have zero weighted trace.")
    print(f"Negative controls: {bad_sharp} wrong reverse entries and "
          f"{unweighted} spurious unweighted traces.")

    # Erasing a site Y = 0 + 1 + 1. The second tau tests the
    # off-diagonal matrix units between equivalent summands.
    labels = (0, 1, 1)
    total = sum((dim[y] for y in labels), zero)
    for j in both:
        assert sum((dim[i] for y in labels for i in both if j in fuse(y, i)),
                   zero) == dim[j]*total
    entries = 0
    for p, pp, k, j, d in product(both, repeat=5):
        if d not in fuse(p, j) or d not in fuse(pp, j):
            continue
        for alpha, beta in product(range(len(labels)), repeat=2):
            y, yy = labels[alpha], labels[beta]
            if k not in fuse(p, y) or k not in fuse(pp, yy):
                continue
            # Opposite frame calculation (3) against matrix units of End(UY).
            lhs = sum((dim[i]*assoc(p, y, i, d, k, j)*assoc(pp, yy, i, d, k, j)
                       for i in both if alpha == beta), zero)/(total*dim[j])
            rhs = dim[k]/(total*dim[p]) if p == pp and alpha == beta else zero
            assert lhs == rhs
            entries += 1

    enlargements = 0
    for w, ww, v, j, h in product(both, repeat=5):
        if h not in fuse(w, v) or h not in fuse(ww, v):
            continue
        for alpha, beta in product(range(len(labels)), repeat=2):
            y, yy = labels[alpha], labels[beta]
            if j not in fuse(y, w) or j not in fuse(yy, ww):
                continue
            # Embed into End(YWV) before tracing Y or trace first.
            lhs = sum((dim[d]*assoc(y, w, v, d, j, h)*assoc(yy, ww, v, d, j, h)
                       for d in both if alpha == beta), zero)/(total*dim[h])
            rhs = dim[j]/(total*dim[w]) if w == ww and alpha == beta else zero
            assert lhs == rhs
            enlargements += 1
    print(f"Weighted erasure: {entries} opposite-frame entries and "
          f"{enlargements} enlargements.")


def ensemble_overlap():
    # exp(-S(tau)-C_X-C_Y) in a stationary ensemble with the same traces
    # in each source and target block. Exponentiate the costs exactly.
    def lower(weights, x, eigenvalues):
        result = 1
        for p in eigenvalues:
            if p:
                result *= p ** p
        for r, block in zip(weights, x):
            if r:
                result /= r ** (2 * r * block.trace())
        return result.simplify()

    weights = (2, 1)
    x = (diag(Rational(2, 5), 0, 0), diag(0, Rational(1, 5), 0))
    tau = 2 * x[0] + x[1]
    assert lower(weights, x, tau.diagonal()) == sum(x, zeros(3)).norm()**2 == Rational(1, 5)
    # Rotate the second singular ensemble in the support of its weighted state.
    x = (diag(Rational(1, 4), 0, 0), diag(0, Rational(1, 2), 0))
    unitary = Matrix([[1, I, 0], [I, 1, 0], [0, 0, sqrt(2)]]) / sqrt(2)
    y = tuple(unitary * a * unitary.H for a in x)
    tau = 2 * x[0] + x[1]
    assert 2 * y[0] + y[1] == tau and x[0] * y[0] != y[0] * x[0]
    value = (sum(x, zeros(3)) * sum(y, zeros(3))).trace()
    assert value == Rational(9, 32) > lower(weights, x, tau.diagonal()) == Rational(1, 4)
    # Orthogonal weighted states fail the uncorrected bound even with this
    # regularization. Here the entropy and both preparation costs vanish.
    d = Rational(1, 8)
    a, b = diag(1, 0), diag(0, 1)
    assert (a * b).trace() == 0
    assert d / (1 + d) < ((a + d * eye(2)) * (b + d * eye(2))).trace() < 1
    print("Ensembles: equality at 1/5, noncommuting 9/32 > 1/4,"
          " nonstationary control fails without correction.")


def run():
    ensemble_overlap()
    registers()
    swaps()
    affinity()
    fibonacci()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    run()
