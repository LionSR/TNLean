"""Optional double-precision stress test. All theorem inputs are independent of this."""

import math
import numpy as np


def solve(n, s, slot=0):
    m = n // 2 - s
    grid = np.arange(n - m, dtype=float) - (n - m - 1) / 2
    if s:
        vac = [grid[slot], grid[-1]]
        vals = np.delete(grid, [slot, n - m - 1])
    else:
        vac, vals = [], grid
    # Initial guess via the infinite-density quantile, moved inside
    # the two edges to avoid the artificial infinity at |I|=n/4.
    x = np.arcsinh(np.tan(2 * np.pi * vals / (n + 2))) / np.pi

    def delta(y):
        diff = y[:, None] - y[None, :]
        return 2 * n * np.arctan(2 * y) - 2 * np.arctan(diff).sum(axis=1) - 2 * np.pi * vals

    for _ in range(40):
        r = delta(x)
        norm = max(abs(r))
        if norm <= 2e-12 * n:
            break
        kernel = 2 / (1 + (x[:, None] - x[None, :])**2)
        jac = np.diag(4 * n / (1 + 4 * x**2) - kernel.sum(axis=1)) + kernel
        step = np.linalg.solve(jac, r)
        for it in range(20):
            trial = x - step * (0.5**it)
            if max(abs(delta(trial))) < norm:
                x = trial
                break
        else:
            raise ArithmeticError("Line search failed")
    assert np.all(np.diff(x) > 0) and max(abs(delta(x))) < 3e-12 * n
    energy = -np.sum(0.5 / (x**2 + 0.25))
    phase = np.prod((x + 0.5j) / (x - 0.5j))
    p = np.pi * (m % 2) + (2 * np.pi / n) * sum(vac)
    assert abs(phase - np.exp(1j * p)) < 1e-8
    order = np.arange(1, m + 1) - m / 2
    high = order - n * np.arctan(np.sinh(np.pi * x)) / (2 * np.pi)
    discrepancy = max(0.5 * s, max(abs(high)), max(abs(high - 1)))
    scaled = n * (energy + n * math.log(2) - np.pi / 2 * abs(np.sin(p)))
    return energy, discrepancy, scaled


def run():
    print("N   samples  max count error   min and max of N times energy residual")
    for n in (4, 6, 8, 10, 12, 16, 32, 64, 128, 256, 512, 1024):
        count = n // 2
        slots = range(count) if n <= 64 else sorted({0, 1, count // 7, count // 2,
                                                      2 * count // 3, count - 2, count - 1})
        out = [solve(n, 0)] + [solve(n, 1, j) for j in slots]
        _, ds, es = map(np.array, zip(*out))
        assert es.min() >= -0.75 * n * (1 / (n - 1) + 1 / (n + 1)) - 1e-6
        print(f"{n:4d} {len(out):6d} {ds.max():14.8f} {es.min():16.8f} {es.max():16.8f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are enabled.")
    run()
