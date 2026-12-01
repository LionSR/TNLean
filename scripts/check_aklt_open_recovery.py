#!/usr/bin/env python3
"""Exact arithmetic checks for the open AKLT buffer-recovery benchmark."""

from fractions import Fraction


# Real representative: the third matrix is i sigma_y; the phase is local.
PAULI = ((0, 1, 1, 0), (1, 0, 0, -1), (0, 1, -1, 0))
IDENTITY = (1, 0, 0, 1)
BELL = IDENTITY


def mul(a, b):
    """Multiply 2 by 2 matrices with entries in row-major order."""
    return tuple(
        sum(a[2 * i + k] * b[2 * k + j] for k in range(2))
        for i in range(2)
        for j in range(2)
    )


def transpose(a):
    return a[0], a[2], a[1], a[3]


def transfer(a):
    terms = [mul(mul(p, a), transpose(p)) for p in PAULI]
    return tuple(Fraction(sum(c), 3) for c in zip(*terms, strict=True))


def check_cap_defect():
    """Check the cap compression as an equality of quadratic forms."""
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    outputs = [transfer(e) for e in basis]
    for i, ei in enumerate(basis):
        for j, ej in enumerate(basis):
            inner = sum(a * b for a, b in zip(ei, ej, strict=True))
            filtered = sum(
                a * b for a, b in zip(outputs[i], outputs[j], strict=True)
            )
            expected = Fraction(8, 9) * (inner - Fraction(BELL[i] * BELL[j], 2))
            assert inner - filtered == expected


def check_gram(length, words):
    """Check the full endpoint density, rather than only its eigenvalues."""
    normalizer = 2 * 3**length
    t = Fraction(-1, 3) ** length
    for i in range(4):
        for j in range(4):
            observed = Fraction(sum(w[i] * w[j] for w in words), normalizer)
            expected = (1 - t) * int(i == j) / 4 + t * BELL[i] * BELL[j] / 2
            assert observed == expected


def main():
    check_cap_defect()
    words = [IDENTITY]
    for length in range(1, 10):
        words = [mul(w, p) for w in words for p in PAULI]
        check_gram(length, words)
    print("Exact cap compression and 9 open AKLT endpoint spectra verified.")


if __name__ == "__main__":
    main()
