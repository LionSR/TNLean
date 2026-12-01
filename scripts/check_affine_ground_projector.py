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
    print(f'Exact checks passed for {single} single-chain and {paired} two-chain Hamiltonians.')


if __name__ == '__main__':
    main()
