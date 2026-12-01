"""Enumerate the finite-cut identities in docs/formalization/toric-code-boundary-gibbs.md."""

from fractions import Fraction
from itertools import product
from math import prod


def signs(count):
    return product((-1, 1), repeat=count)


def toric_word(corners):
    return tuple(u * v for u, v in zip(corners, corners[1:] + corners[:1]))


def check_toric_pair(amplitude):
    """Build the open-map columns from Eq. (26), omitting their common scalar."""
    squared = amplitude**2
    columns = {}
    weights = {}
    for boundary in signs(6):
        left, north, south, right, upper, lower = boundary
        column = {}
        for shared in (-1, 1):
            word = toric_word((left, north, shared, south)) + toric_word(
                (shared, upper, right, lower)
            )
            column[word] = amplitude ** sum(word)
        columns[boundary] = column
        pair = left * (north + south) + right * (upper + lower)
        field = north + south + upper + lower
        weights[boundary] = squared**pair * (squared**field + squared**-field)
        # Projecting the exponential of the pair terms plus a longitudinal field.
        assert weights[boundary] == squared ** (pair + field) + squared ** (pair - field)

    for first, column in columns.items():
        for second, other in columns.items():
            overlap = sum(value * other.get(word, 0) for word, value in column.items())
            equivalent = first == second or first == tuple(-v for v in second)
            assert overlap == (weights[first] if equivalent else 0)

    # exp(16*c4), fixing the two end legs. Pair contributions cancel exactly.
    signed_product = prod(
        weights[1, n, s, 1, upper, lower] ** (n * s * upper * lower)
        for n, s, upper, lower in signs(4)
    )
    cosh2 = (squared**2 + squared**-2) / 2
    cosh4 = (squared**4 + squared**-4) / 2
    assert signed_product == (cosh4 / cosh2**4) ** 2

    # A product gauge flips one central sign in the second cosh.
    for n, s, upper, lower in signs(4):
        central = n + s + upper + lower
        flipped = central - 2*n
        first = (squared**central + squared**-central) / 2
        second = (squared**flipped + squared**-flipped) / 2
        pairs = 1 + s*upper + s*lower + upper*lower
        assert (first * second / cosh2)**4 == cosh4**pairs
    if amplitude == 1:
        assert signed_product == 1
    else:
        assert signed_product < 1


def check_strip_coefficient(length, squared):
    """Compute exp(4**length times the central pair coefficient) exactly."""
    nconfig = 4**length
    middle = length // 2
    signed_product = Fraction(1)
    for cut in signs(2*length):
        columns = [cut[2*i] + cut[2*i+1] for i in range(length)]
        weight = squared**(columns[0] + columns[-1])
        for left, right in zip(columns, columns[1:]):
            field = left + right
            weight *= squared**field + squared**-field
        signed_product *= weight ** (cut[2*middle] * cut[2*middle+1])
    cosh4 = (squared**4 + squared**-4) / 2
    assert signed_product == cosh4**(nconfig//4)


def check_injective_region(cells, squared):
    """Sum the internal matched signs, retaining each cut half-edge separately."""
    incident = {}
    for x, y in cells:
        neighbors = ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
        incident[x, y] = [tuple(sorted(((x, y), w))) for w in neighbors]
    edges = set(edge for local in incident.values() for edge in local)
    interior = sorted(edge for edge in edges if all(v in cells for v in edge))
    boundary = sorted(edges - set(interior))
    cosh = (squared + 1 / squared) / 2
    tanh = (squared - 1 / squared) / (2 * cosh)
    for fixed in signs(len(boundary)):
        values = dict(zip(boundary, fixed))
        total = 0
        for hidden in signs(len(interior)):
            values.update(zip(interior, hidden))
            energy = sum(prod(values[e] for e in local) for local in incident.values())
            total += squared**energy
        expected = cosh ** len(cells) * (1 + tanh ** len(cells) * prod(fixed))
        assert total / 2 ** len(interior) == expected


def main():
    square = {(0, 0), (1, 0), (0, 1), (1, 1)}
    for amplitude in (Fraction(16, 17), Fraction(1), Fraction(17, 16)):
        check_toric_pair(amplitude)
        for length in (3, 4):
            check_strip_coefficient(length, amplitude**2)
        for cells in ({(0, 0)}, square - {(0, 0)}, square):
            check_injective_region(cells, amplitude**2)
    print("Verified the two-site toric Gram, strip coefficients, and injective cut weights.")


if __name__ == "__main__":
    main()
