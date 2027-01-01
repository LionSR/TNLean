"""Exact small systems for the symmetry-boundary note. Requires SymPy."""

from collections import Counter
from itertools import permutations, product

from sympy import I, Matrix, diag, eye, kronecker_product, simplify, sqrt, zeros


def interval_readings():
    # Independent endpoints of the regular Vec(Z2) module. The path basis is
    # (starting vertex, bit string). The ending vertex adds the total parity.
    for length in range(1, 5):
        words = list(product(range(2), repeat=length))
        paths = list(product(range(2), words))
        readings = []
        for flip, start, end in product(range(2), repeat=3):
            line = zeros(len(paths))
            for col, (m, word) in enumerate(paths):
                if m == start and (m + sum(word)) % 2 == end:
                    line[paths.index((m ^ flip, word)), col] = 1
            readings.append(line)
        # Records are matrix units within each of the two parity blocks.
        assert len(set(tuple(a) for a in readings)) == 8
        for a, b in product(readings, repeat=2):
            assert a * b in [zeros(len(paths)), *readings]
        flip_first = Matrix(len(paths), len(paths), lambda i, j: int(
            paths[i] == (paths[j][0], (1 - paths[j][1][0], *paths[j][1][1:]))))
        assert any(flip_first * a != a * flip_first for a in readings)
        if length >= 2:
            flip_last = Matrix(len(paths), len(paths), lambda i, j: int(
                paths[i] == (paths[j][0], (*paths[j][1][:-1], 1 - paths[j][1][-1]))))
            pair = flip_first * flip_last
            assert all(pair * a == a * pair for a in readings)

    # One-site and two-site tests can both pass before a line is lost.
    nil = Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])
    assert [(nil**n).rank() for n in range(1, 5)] == [2, 1, 0, 0]
    assert [(nil**n).trace() for n in range(1, 5)] == [0] * 4
    # A visible Jordan extension can have arbitrarily many stack coordinates.
    jordan = Matrix([[1, 1], [0, 1]])
    for k in range(1, 7):
        assert Matrix(k, k, lambda i, j: (jordan ** (i + 1))[0, 1] ** j).rank() == k
    print("Intervals: 8 marked units, the odd test fails, the paired test passes.")


def cut_counts():
    swap = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    phi = (1 + sqrt(5)) / 2
    fib = Matrix([[0, 1], [1, 1]])
    sigma = Matrix([[0, 0, 1], [0, 0, 1], [1, 1, 0]])
    std = Matrix([[0, 0, 1], [0, 0, 1], [1, 1, 1]])
    assert fib**2 == eye(2) + fib
    assert sigma**2 == eye(3) + swap and sigma * swap == sigma
    assert std**2 == eye(3) + swap + std and std * swap == std
    for mats, dims in [([eye(2), fib], [1, phi]),
                       ([eye(3), swap, sigma], [1, 1, sqrt(2)]),
                       ([eye(3), swap, std], [1, 1, 2])]:
        d = Matrix(dims)
        total = d.dot(d)
        regular = sum((a * m for a, m in zip(dims, mats)), zeros(len(dims)))
        assert simplify(regular - d * d.T).is_zero_matrix
        assert simplify(regular**2 - total * regular).is_zero_matrix
        for pairs, charge in zip(mats, dims):
            assert simplify((pairs.T * regular * pairs).trace() - total * charge**2) == 0
    assert (sigma.T * (eye(3) + swap + sqrt(2) * sigma) * sigma).trace() == 8
    # For Ising each entry is 0 or 1 by the row squared-norm constraint.
    for inv in (eye(2), Matrix([[0, 1], [1, 0]])):
        for x, y, z in product(range(2), repeat=3):
            action = Matrix([[x, y], [y, z]])
            assert action**2 != eye(2) + inv or action * inv != action
    print("Regular actions: Fibonacci, Ising and Rep(S3). Ising defect count 8 > 4.")


def vacuum_projection():
    # Six individual group elements give diagonal sectors for Rep(S3).
    # The two-dimensional irrep is the sum-zero plane of the permutation module.
    plane = eye(3) - Matrix.ones(3) / 3
    chars = []
    defects = []
    for p in permutations(range(3)):
        perm = Matrix(3, 3, lambda i, j: int(i == p[j]))
        left = (eye(1), Matrix([[perm.det()]]), perm * plane)
        right = (eye(1), eye(1), plane)
        chars.append([a.trace() for a in left])
        defects.append(sum(d * ((a - b).H * (a - b)).trace()
                           for d, a, b in zip((1, 1, 2), left, right)))
    unit, sign, standard = (diag(*col) for col in zip(*chars))
    assert sign**2 == unit and standard**2 == unit + sign + standard
    average = (unit + sign + 2 * standard) / 6
    assert average == diag(1, 0, 0, 0, 0, 0)
    assert diag(*defects) == 12 * (unit - average).H * (unit - average)
    # A nonunitary similarity retains fusion but changes orthogonality.
    change = eye(6)
    change[0, 1] = 1
    skew = change * average * change.inv()
    assert skew**2 == skew and skew.H != skew
    print("Vacuum: exact Rep(S3) open discrepancy and a nonorthogonal fusion control.")


def cut_induction():
    # Noncommuting group labels in Vec(S3). Check every simple right block
    # of (2) in exterior.md at an empty cut. Use nonsymmetric site multiplicities deliberately.
    group = list(permutations(range(3)))

    def mul(*args):
        out = (0, 1, 2)
        for p in args:
            out = tuple(out[x] for x in p)
        return out

    def inv(p):
        return tuple(p.index(j) for j in range(3))

    site = dict(zip(group, [1, 2, 1, 1, 1, 3]))
    two = Counter()
    for u, v in product(group, repeat=2):
        two[mul(u, v)] += site[u] * site[v]
    wrong = 0
    for a in group:
        source, target, untwisted = Counter(), Counter(), Counter()
        for i, j in product(group, repeat=2):
            source[mul(i, a, j)] += two[mul(i, j)]
            target[mul(i, inv(j), a, j)] += two[i]
            untwisted[mul(i, a)] += two[i]
        assert source == target
        wrong += source != untwisted
    assert wrong > 0
    # An actual ordered hole Y with one repeated grade. Check (2)
    # block by block, retaining both copies and the left input charge.
    hole = [group[1], group[2], group[2]]
    full = Counter()
    for u, y, v in product(group, hole, group):
        full[mul(u, y, v)] += site[u] * site[v]
    bad = 0
    for a in group:
        source, target, reversed_leg = Counter(), Counter(), Counter()
        for i, j, y, z in product(group, group, hole, hole):
            source[mul(i, a, z, j)] += full[mul(i, y, j)]
            target[mul(i, inv(j), inv(y), a, z, j)] += full[i]
            reversed_leg[mul(i, inv(y), inv(j), a, z, j)] += full[i]
        assert source == target
        bad += source != reversed_leg
    assert bad > 0
    print(f"Central induction: 72 blocks. Missing bend fails {wrong}/6, reversed order {bad}/6.")


def exterior_fields():
    # Two outside bits i,j. A hole basis y may carry repeated parity.
    # A matrix element can survive the outside diagonal algebra precisely
    # when i and j agree on both sides. Each Fourier coefficient below
    # is a localized field with charge (g, character) in the parity center.
    sizes = []
    for grades in [(0,), (0, 1), (0, 0, 1)]:
        states = [[(i, y, j) for i, y, j in product(
            range(2), range(len(grades)), range(2)) if i ^ grades[y] ^ j == r]
            for r in range(2)]
        dims = []
        fields = {}
        for r, s in product(range(2), repeat=2):
            positions = [(p, q) for p, row in enumerate(states[s])
                         for q, col in enumerate(states[r]) if row[::2] == col[::2]]
            cols = []
            for v, u, sign in product(range(len(grades)), range(len(grades)), range(2)):
                if grades[u] ^ grades[v] != r ^ s:
                    continue
                a = zeros(len(states[s]), len(states[r]))
                for p, q in positions:
                    if states[s][p][1] == v and states[r][q][1] == u:
                        a[p, q] = (-1) ** (sign * states[r][q][-1])
                fields[r, s, v, u, sign] = a
                cols.append([a[p, q] for p, q in positions])
            assert len(cols) == len(positions) == Matrix(cols).rank()
            dims.append(len(cols))
        for (r, s, v, u, sign), a in fields.items():
            assert a.T == fields[s, r, u, v, sign]
            for (t, h, w, x, parity), b in fields.items():
                if t == s:
                    expected = fields[r, h, w, u, sign ^ parity] if v == x else zeros(
                        len(states[h]), len(states[r]))
                    assert b * a == expected
        sizes.append(dims[:2])
    assert sizes == [[2, 0], [4, 4], [10, 8]]
    print("Exterior: within/between ranks 2/0, 4/4, 10/8. All products and adjoints pass.")


def pauli(length, word):
    each = {"I": eye(2), "X": Matrix([[0, 1], [1, 0]]),
            "Y": Matrix([[0, -I], [I, 0]]), "Z": diag(1, -1)}
    return kronecker_product(*(each[word.get(i, "I")] for i in range(length)))


def fixed_points():
    # Q = 0 + 1 in Vec(Z2), in the one-vertex and the regular path module.
    for length in range(3, 6):
        unit = eye(2**length)
        x = [pauli(length, {i: "X"}) for i in range(length)]
        interior = unit
        for i in range(length - 1):
            interior = interior * (unit + x[i] * x[i + 1]) / 2
        assert interior.rank() == 2 and interior**2 == interior
        for left, right in product((1, -1), repeat=2):
            marked = (unit + left * x[0]) * interior * (unit + right * x[-1]) / 4
            assert marked.rank() == int(left == right)
        parity = pauli(length, dict.fromkeys(range(length), "Z"))
        for sign in (1, -1):
            seam = sign * x[-1] * x[0]
            closed = interior * (unit + seam) / 2
            assert closed.rank() == (2 if sign == 1 else 0)
            assert ((unit + parity) * closed / 2).rank() == int(sign == 1)
            # In the regular path module a word is a cycle of vertex bits
            # with final endpoint shifted by twist t. Flipping consecutive
            # edge labels acts on one vertex, including at the seam.
            twist = int(sign < 0)
            path = {}
            for bits in product(range(2), repeat=length):
                edges = tuple(a ^ b for a, b in zip(bits, (*bits[1:], bits[0] ^ twist)))
                path[bits[0], edges] = bits
            projected = unit
            for i in range(length):
                move = zeros(2**length)
                for (start, edges), vertices in path.items():
                    new = tuple(a ^ int(j in ((i - 1) % length, i))
                                for j, a in enumerate(edges))
                    dest = path[start ^ int(i == 0), new]
                    move[int("".join(map(str, dest)), 2), int("".join(map(str, vertices)), 2)] = 1
                assert move == x[i]
                projected = projected * (unit + move) / 2
            assert projected.rank() == 1
    print("Open ends and twists: fixed-point traces (2,0) and (1,1) for lengths 3–5.")


def ising_twists():
    # The regular Ising module in a real F-symbol gauge. Labels 0, 1, 2
    # stand for the unit, psi and sigma. All multiplicities are one or zero.
    dim = [1, 1, sqrt(2)]

    def fusion(a, b):
        if a == b == 2:
            return (0, 1)
        if 2 in (a, b):
            return (2,)
        return (a ^ b,)

    def f(a, b, c, r, left, right):
        if left not in fusion(a, b) or r not in fusion(left, c):
            return 0
        if right not in fusion(b, c) or r not in fusion(a, right):
            return 0
        if a == b == c == 2:
            return (-1)**(left * right) / sqrt(2)
        return -1 if (a, b, c, r) in [(1, 2, 1, 2), (2, 1, 2, 1)] else 1

    def paths(d, a, b):
        return [(m, n, p) for m in range(3) for n in fusion(m, a)
                for p in fusion(d, m) if p in fusion(n, b)]

    def rotate(d, a, b, weighted=True):
        old, new = paths(d, a, b), paths(d, b, a)
        mat = zeros(len(new), len(old))
        for col, (m, n, p) in enumerate(old):
            for r in fusion(d, n):
                if r in fusion(p, a):
                    x = f(d, m, a, r, p, n)
                    if weighted:
                        x *= sqrt(dim[m] * dim[r]) / sqrt(dim[n] * dim[p])
                    mat[new.index((n, p, r)), col] = x
        return mat

    unweighted_failures = 0
    for d, a, b in product(range(3), repeat=3):
        rot = rotate(d, a, b)
        assert rot.H * rot == eye(rot.cols) and rot.rows == rot.cols
        raw = rotate(d, a, b, False)
        unweighted_failures += raw.H * raw != eye(raw.cols)
    assert unweighted_failures > 0

    # Cross a sigma past z=(sigma, sigma) using opposite braidings.
    # The common R phases cancel, leaving the ratios -i and i.
    h = Matrix([[1, 1], [1, -1]]) / sqrt(2)
    crossing = h * diag(1, -I) * h * diag(1, I) * h
    assert simplify(crossing.H * crossing) == eye(2)
    rows = [(d, m, n, p) for d in (0, 1) for m, n, p in paths(d, 2, 2)]
    embed = zeros(len(rows), 2)
    for row, (d, m, n, p) in enumerate(rows):
        for a in (0, 1):
            c = crossing[d, a] if m == 2 else int(d == a) * (-1)**(m * p)
            embed[row, a] = sqrt(dim[m] * dim[p]) * f(m, 2, 2, p, n, a) * c / 2
    assert simplify(embed.H * embed) == eye(2)
    shift = diag(rotate(0, 2, 2), rotate(1, 2, 2))
    image = shift * embed
    assert simplify(image - embed * (embed.H * image)).is_zero_matrix

    # Every matrix unit on two physical sites cut at the seam. Fix the
    # outer pair (m,p) and change the intermediate label n to k.
    count = 0
    for m, p, n, k in product(range(3), repeat=4):
        if not all(q in fusion(m, 2) and p in fusion(q, 2) for q in (n, k)):
            continue
        physical = zeros(len(rows))
        for d in (0, 1):
            s, t = (d, m, n, p), (d, m, k, p)
            if s in rows:
                physical[rows.index(t), rows.index(s)] = 1
        expected = diag(*(dim[m] * dim[p] * f(m, 2, 2, p, n, a)
                          * f(m, 2, 2, p, k, a) for a in (0, 1))) / 4
        assert simplify(embed.H * physical * embed - expected).is_zero_matrix
        count += 1
    assert count == 8
    # A pinned psi leaves a single untwisted ground path and no vacuum.
    traces = [sum(len(set(fusion(d, m)) & set(fusion(m, 1))) for m in range(3))
              for d in range(3)]
    assert traces == [1, 3, 0]
    print(f"Ising: 27 rotations, {unweighted_failures} fail unweighted. "
          f"{count} physical units and pinned counts {traces}.")


def repeated_twist():
    # For regular Vec(S3), z=(identity class, standard representation)
    # restricts to two copies of the same simple twist. Take the interval
    # object to be the unit. There is one path for each starting group element.
    basis = Matrix.hstack(Matrix([1, -1, 0]) / sqrt(2), Matrix([1, 1, -2]) / sqrt(6))
    group = list(permutations(range(3)))
    rep = [basis.T * Matrix(3, 3, lambda i, j: int(i == p[j])) * basis for p in group]
    embed = Matrix.vstack(*(r for r in rep)) / sqrt(6)
    assert embed.H * embed == eye(2)
    for m in range(6):
        block = embed[2 * m:2 * m + 2, :]
        assert block.H * block == eye(2) / 6
    # Relabel by a moving cut. Each local block is transported by the
    # same rotation of the two-dimensional central input.
    for p, r in zip(group, rep):
        transport = Matrix(6, 6, lambda i, j: int(
            tuple(group[i][h] for h in p) == group[j]))
        assert kronecker_product(transport, eye(2)) * embed == embed * r
    pair = Matrix(6, 2, list(embed[:, 0]))
    rho = pair * pair.H
    assert rho.rank() == 2 and rho.trace() == 1 and rho.diagonal() == Matrix.ones(1, 6) / 6
    first = pair[:, 0] * pair[:, 0].H
    assert first.diagonal() != rho.diagonal() * first.trace()
    print("Repeated twist: one physical copy, mixed rank two. Dropping a component fails.")


def duality_orbit():
    # The known frustration-free Ising self-dual point of
    # Seiberg, Seifnashri and Shao, section 4.2, in the Z-parity convention.
    # Each kernel condition equates two amplitudes. A 1 at j permits
    # flipping its two neighbors on the left or its two neighbors on the right.
    for length in range(3, 11):
        unseen = set(range(1 << length))
        components = []
        while unseen:
            run = [unseen.pop()]
            for x in run:
                for j, direction in product(range(length), (-1, 1)):
                    if (x >> j) & 1:
                        a, b = (j + direction) % length, (j + 2 * direction) % length
                        y = x ^ (1 << a) ^ (1 << b)
                        if y in unseen:
                            unseen.remove(y)
                            run.append(y)
            assert len({x.bit_count() % 2 for x in run}) == 1
            components.append((run[0].bit_count() % 2, len(run)))
        half = 1 << (length - 1)
        assert sorted(components) == [(0, 1), (0, half - 1), (1, half)]
    print("Kramers-Wannier: two even and one odd zero levels for lengths 3–10.")


def cyclic_cost():
    # In an interval of two sites level costs equal their integer grades.
    # The empty exterior is fixed to the ground configuration.
    for n in range(2, 10):
        costs = [i + j for i, j in product(range(n), repeat=2)]
        assert min(c for c in costs if c > 0) == 1
        assert min(c for c in costs if c > 0 and c % n == 0) == n
        assert min(k for k in range(1, n + 1) if k % n == 0) == n
    # At a fixed exterior of + spins, changes have two or more walls.
    # The two uniform choices on a ring have identical zero wall cost.
    for length in range(2, 10):
        words = list(product(range(2), repeat=length))
        fixed = [sum(x != y for x, y in zip((0,) + w, w + (0,))) for w in words]
        ring = [sum(x != y for x, y in zip(w, w[1:] + w[:1])) for w in words]
        assert fixed.count(0) == 1 and ring.count(0) == 2
        assert min(c for c in fixed if c) == min(c for c in ring if c) == 2
    print("Gap comparison: cyclic costs n and 1 for n=2..9, one vs two vacua for ordered bits.")


def return_channels():
    # The overlap of the two vacuum fusions in the recoupling of three
    # identical self-dual simples. The alternatives exhaust the norm.
    phi = (1 + sqrt(5)) / 2
    for dim, others, recouple in [
        (sqrt(2), 1, Matrix([[1, 1], [1, -1]]) / sqrt(2)),
        (phi, phi, Matrix([[1 / phi, sqrt(1 / phi)], [sqrt(1 / phi), -1 / phi]])),
    ]:
        assert simplify(recouple.H * recouple) == eye(2)
        for i, channel in enumerate((1, others)):
            assert simplify(recouple[0, i]**2 - channel / dim**2) == 0
    # The three fusion projections of the standard representation in
    # Rep(S3) become scalars when the second leg is traced out.
    singlet = Matrix([1, 0, 0, 1])
    sign = Matrix([0, 1, -1, 0])
    p, q = singlet * singlet.H / 2, sign * sign.H / 2
    for proj in (p, q, eye(4) - p - q):
        reduced = Matrix(2, 2, lambda i, j: sum(
            proj[2 * i + r, 2 * j + r] for r in range(2)))
        assert reduced == proj.rank() * eye(2) / 2
        assert reduced / 2 == proj.rank() * eye(2) / 4
    print("Charge return: exact Ising, Fibonacci and Rep(S3) channel weights.")


def tlj_open():
    # Evans, section 8.1. Similarity by the square roots of the path
    # weights removes square roots of individual quantum dimensions.
    counts = []
    for k, delta in [(2, sqrt(2)), (3, (1 + sqrt(5)) / 2), (4, sqrt(3))]:
        weights = [0, 1]
        for _ in range(k + 1):
            weights.append(simplify(delta * weights[-1] - weights[-2]))
        assert weights[-1] == 0
        paths = [(1,)]
        for _ in range(8):
            paths = [(*run, j) for run in paths for j in (run[-1] - 1, run[-1] + 1)
                     if 1 <= j <= k + 1]
        paths = [run for run in paths if run[-1] == 1]
        counts.append(len(paths))
        labels = {path: i for i, path in enumerate(paths)}
        bonds = []
        for i in range(1, 8):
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
            assert simplify(mat**2 - mat).is_zero_matrix
            bonds.append(mat)
        for i, m in enumerate(bonds):
            for j, n in enumerate(bonds):
                if abs(i - j) == 1:
                    assert simplify(delta**2 * m * n * m - m).is_zero_matrix
                if abs(i - j) > 1:
                    assert m * n == n * m
        graph = sum(bonds, zeros(len(paths)))
        reached = [0]
        for i in reached:
            for j in range(len(paths)):
                if graph[j, i] != 0 and j not in reached:
                    reached.append(j)
        assert len(reached) == len(paths)
    assert counts == [8, 13, 14]
    print(f"Open TLJ: exact relations and connected vacuum blocks of dimensions {counts}.")


def disk():
    # Vec(Z2) on 3x3 vertices. Keep one exterior bit per perimeter vertex,
    # with the other corner stubs trivial. Interior even parity is compulsory.
    rim = (0, 1, 2, 5, 8, 7, 6, 3)
    edges = [(i, i + 1) for i in range(9) if i % 3 < 2] + [(i, i + 3) for i in range(6)]

    def edge(a, b):
        return 1 << edges.index(tuple(sorted((a, b))))

    def plaquette(i):
        return edge(i, i + 1) ^ edge(i + 1, i + 4) ^ edge(i + 4, i + 3) ^ edge(i + 3, i)

    flips = {0}
    for i in (0, 1, 3, 4):
        flips |= {x ^ plaquette(i) for x in flips}
    assert len(flips) == 16
    fibres = {}
    for labelling in range(1 << len(edges)):
        odd = [0] * 9
        for k, (i, j) in enumerate(edges):
            bit = (labelling >> k) & 1
            odd[i] ^= bit
            odd[j] ^= bit
        if odd[4]:
            continue
        word = sum(odd[i] << k for k, i in enumerate(rim))
        fibres.setdefault(word, set()).add(labelling)
    assert set(fibres) == {x for x in range(256) if x.bit_count() % 2 == 0}
    for word, fibre in fibres.items():
        assert fibre == {next(iter(fibre)) ^ f for f in flips}
        for i in range(len(rim)):
            string = 0
            for length in range(1, len(rim) - 1):
                j = (i + length) % len(rim)
                string ^= edge(rim[j - 1], rim[j])
                # The two exterior flips lift along either kind of corner.
                assert {x ^ string for x in fibre} == fibres[word ^ (1 << i) ^ (1 << j)]
    print("Disk: 128 even boundary words, 16 plaquette fillings each. All proper arcs pass.")


def energy_window():
    # On a ring of adjacent endpoints (a_i, b_i), legal matches b_i = a_(i+1)
    # force even parity of physical bits a_i XOR b_i. The target has odd parity.
    strength, window = 2, 4
    penalty = 16 * strength + window + 1
    for n in range(3, 8):
        legal, full = Counter(), Counter()
        minimum_defective = 2 * n
        for bits in product(range(2), repeat=2 * n):
            a, b = bits[::2], bits[1::2]
            violations = [b[i] != a[(i + 1) % n] for i in range(n)]
            bad = sum(violations)
            costs = [2 * int((a[i] ^ b[i]) != int(i == 0)) for i in range(n)]
            kept = sum(c for i, c in enumerate(costs) if not (violations[i - 1] or violations[i]))
            full[kept + penalty * bad] += 1
            if not bad:
                legal[sum(costs)] += 1
            else:
                minimum_defective = min(kept, minimum_defective)
                assert kept + penalty * bad >= 2 + (penalty - 16 * strength) * bad
        assert min(legal) == 2 and minimum_defective == 0
        assert all(legal[e] == full[e] for e in range(2 + window + 1))
    print("Frustrated ring: defects save energy without penalties. Protected multiplicities agree.")


def fermions():
    # Four-site Fourier waves use only Gaussian rationals.
    size = 4
    unit = eye(2**size)

    def annihilate(k):
        prefix = dict.fromkeys(range(k), "Z")
        return (pauli(size, {**prefix, k: "X"}) + I * pauli(size, {**prefix, k: "Y"})) / 2

    modes = [sum((I**(-j * k) * annihilate(j) for j in range(size)), zeros(16)) / 2
             for k in range(size)]
    omega = modes[0].H * modes[1].H * unit[:, 0]
    pairs = [(modes[2], modes[1].H), (modes[3], modes[0].H)]
    excited = [a.H * b.H * omega for a, b in pairs]
    tests = Matrix.hstack(omega, *excited)
    assert simplify(tests.H * tests) == eye(3)

    def expect(op):
        return (omega.H * op * omega)[0].expand()

    def graded(a, op, odd):
        return a * op + (1 if odd else -1) * op * a

    def double(a, op):
        return graded(a, graded(op, a.H, False), True)

    count = 0
    for j in range(size - 1):
        for word in ("IZ", "ZI", "ZZ", "XX", "YY", "XY", "YX"):
            op = pauli(size, {j: word[0], j + 1: word[1]})
            for i, (a, b) in enumerate(pairs):
                sub = double(a, op) + double(b, op) + double(b, double(a, op))
                assert double(b, op) == -double(b.H, op)
                assert ((excited[i].H * op * excited[i])[0] - expect(op + sub)).expand() == 0
                c, d = pairs[1 - i]
                first = graded(b, graded(a, op, False), True)
                last = graded(graded(first, c.H, False), d.H, True)
                assert ((excited[i].H * op * excited[1 - i])[0] - expect(last)).expand() == 0
                count += 1
    assert count == 42
    print("Fermi edge: 42 exact diagonal and off-diagonal four-commutator tests.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    interval_readings()
    cut_counts()
    cut_induction()
    exterior_fields()
    vacuum_projection()
    fixed_points()
    ising_twists()
    repeated_twist()
    duality_orbit()
    cyclic_cost()
    return_channels()
    tlj_open()
    disk()
    energy_window()
    fermions()
