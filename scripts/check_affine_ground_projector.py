"""Exact finite checks of the affine qubit constraints in the ground-projector construction.

All matrices are in the computational basis ordered from left to right. The row on
the right is reflected. Positive semidefiniteness is tested by exact symmetric
fraction-free elimination. These finite cases supplement the length-independent proof.
"""
from fractions import Fraction
from itertools import product
from math import lcm

SCALE = lcm(257, 258, 2)


def add_local_projector(matrix, sites, coefficients):
    """Embed a rank-one projector with the specified site order, scaled by SCALE."""
    dimension = len(matrix)
    count = dimension.bit_length() - 1
    masks = [1 << (count - 1 - site) for site in sites]
    denominator = sum(value * value for value in coefficients)
    factor, remainder = divmod(SCALE, denominator)
    assert remainder == 0
    for spectator in range(dimension):
        if any(spectator & mask for mask in masks):
            continue
        indices = []
        for word in product((0, 1), repeat=len(masks)):
            indices.append(spectator | sum(bit * mask for bit, mask in zip(word, masks)))
        for i, row in enumerate(indices):
            if coefficients[i]:
                for j, column in enumerate(indices):
                    matrix[row][column] += factor * coefficients[i] * coefficients[j]


def row_hamiltonian(left, right=None):
    pairs = [left] if right is None else [left, right]
    count = sum(len(bits) + 1 for bits in pairs)
    dimension = 1 << count
    matrix = [[0] * dimension for _ in range(dimension)]
    for side, bits in enumerate(pairs):
        ordered = list(range(len(bits) + 1)) if side == 0 else list(range(count - 1, len(left), -1))
        add_local_projector(matrix, ordered[:1], [0, 1])
        for u, bit in enumerate(bits):
            add_local_projector(matrix, ordered[u:u+2], [-bit, 16, -1, 0])
    if right is not None:
        add_local_projector(matrix, (len(left), len(left) + 1), [0, 1, -1, 0])
    return matrix


def positive_rank(matrix):
    """Return the rank, failing if a negative or indefinite pivot is encountered."""
    residual = [row.copy() for row in matrix]
    size = len(residual)
    previous = 1
    rank = 0
    for k in range(size):
        pivot = residual[k][k]
        if pivot == 0:
            assert all(residual[k][j] == 0 for j in range(k + 1, size))
            continue
        assert pivot > 0
        for i in range(k + 1, size):
            for j in range(i, size):
                numerator = pivot * residual[i][j] - residual[i][k] * residual[k][j]
                entry, remainder = divmod(numerator, previous)
                assert remainder == 0
                residual[i][j] = residual[j][i] = entry
        rank += 1
        previous = pivot
    return rank


def check_half_gap(matrix):
    """Check a one-dimensional kernel and H² ≥ H/2 without approximating eigenvalues."""
    size = len(matrix)
    assert positive_rank(matrix) == size - 1
    defect = [[2 * sum(a * b for a, b in zip(row, column)) - SCALE * row[j]
               for j, column in enumerate(matrix)] for row in matrix]
    positive_rank(defect)


def output(bits):
    z = Fraction(0)
    for bit in bits:
        z = (z + bit) / 16
    return z


def check_pair(left, right):
    matrix = row_hamiltonian(left, right)
    if left == right:
        check_half_gap(matrix)
        return
    z, w = output(left), output(right)
    e = (z - w) ** 2 / (2 * (1 + z*z) * (1 + w*w))
    assert e > 0
    threshold = e * SCALE / 6
    defect = [[threshold.denominator * entry - (threshold.numerator if i == j else 0)
               for j, entry in enumerate(row)] for i, row in enumerate(matrix)]
    assert positive_rank(defect) == len(matrix)


def check_small_layout():
    """Count all legal classical assignments of a 16-by-8 half-square over GF(2)."""
    height, width = 16, 8
    # Each list gives the generator columns, packed by within-block row.
    layers = [(0, 4, [0b1111]), (3, 8, [0b11110000, 0b11001100])]

    def cell(row, column, register):
        return 1 << (2 * (width * row + column) + register)

    equations = []
    used = 0
    seeds = []
    updates = []
    for depth, block_size, generator in layers:
        for start in range(0, height, block_size):
            for t, column_mask in enumerate(generator, start=1):
                column = depth + t
                seed = 0
                for within in range(block_size):
                    row = start + within
                    v = cell(row, column, 1)
                    seed |= v
                    used |= v
                    if within:
                        equations.append(v | cell(row - 1, column, 1))
                    old = cell(row, column, 0)
                    new = cell(row, column - 1, 0)
                    use_input = (column_mask >> within) & 1
                    equations.append(old | new | (v if use_input else 0))
                    used |= old | new
                    updates.append((column, old, new, v if use_input else 0))
                seeds.append(seed)
            for row in range(start, start + block_size):
                equations.append(cell(row, depth + len(generator), 0))

    count = 2 * width * height
    equations.extend(1 << j for j in range(count) if not (used >> j) & 1)
    pivots = {}
    for equation in equations:
        remainder = equation
        while remainder:
            pivot = remainder.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = remainder
                break
            remainder ^= pivots[pivot]
    assert count - len(pivots) == len(seeds) == 8

    ports = set()
    for message in range(1 << len(seeds)):
        assignment = 0
        for t, seed in enumerate(seeds):
            if (message >> t) & 1:
                assignment |= seed
        for _, old, new, source in sorted(updates, reverse=True):
            parity = bool(assignment & old) ^ bool(assignment & source)
            if parity:
                assignment |= new
        assert all((assignment & eq).bit_count() % 2 == 0 for eq in equations)
        outputs = []
        for row in range(height):
            digits = {depth: int(bool(assignment & cell(row, depth, 0)))
                      for depth, _, _ in layers}
            physical = output(digits.get(u, 0) for u in reversed(range(width - 1)))
            expected = sum(Fraction(bit, 16 ** (depth + 1)) for depth, bit in digits.items())
            assert physical == expected
            outputs.append(physical)
        ports.add(tuple(outputs))
    assert len(ports) == 256
    return len(ports)


def main():
    single = 0
    for length in range(5):
        for bits in product((0, 1), repeat=length):
            check_half_gap(row_hamiltonian(bits))
            single += 1
    paired = 0
    for length in range(3):
        programs = list(product((0, 1), repeat=length))
        for left in programs:
            for right in programs:
                check_pair(left, right)
                paired += 1
    labels = check_small_layout()
    print(f'Two-layer 16-by-16 layout: {labels} matching ground labels.')
    print(f'Exact checks passed for {single} single-chain and {paired} two-chain Hamiltonians.')


if __name__ == '__main__':
    main()
