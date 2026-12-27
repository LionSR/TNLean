"""Numerical check of the asymptotic bin-packing criterion.

A state is a multiset of sector bond dimensions.  b packs into a when the
items of b can be distributed over the bins of a without exceeding capacities.
Criterion (paper, Theorem on stacking): a^n [2]^{o(n)} >= b^n for all n  iff
zeta_a(alpha) >= zeta_b(alpha) for all alpha >= 1, zeta_a(alpha) = sum D^alpha.

The script compares the criterion with first-fit-decreasing packing of the
n-fold Dirichlet powers (FFD is only a sufficient test for packing).
"""
import itertools, math, random
from collections import Counter

def power(a, n):
    c = Counter({1: 1})
    for _ in range(n):
        d = Counter()
        for x, m in c.items():
            for y in a:
                d[x * y] += m
        c = d
    return c

def ffd(bins, items, slack=1):
    """First-fit decreasing with multiplicities; bins scaled by `slack`."""
    free = sorted(((D * slack, m) for D, m in bins.items()), reverse=True)
    free = [[D, m] for D, m in free]          # groups of identical residual capacity
    for E, m in sorted(items.items(), reverse=True):
        need = m
        new = []
        for grp in free:
            cap, cnt = grp
            if need == 0 or cap < E:
                continue
            per = cap // E
            use = min(cnt, -(-need // per))
            placed = min(need, use * per)
            # fully used bins keep the remainder cap - per*E; one bin may be partial
            full, rem = divmod(placed, per)
            grp[1] -= use
            if full:
                new.append([cap - per * E, full])
            if rem:
                new.append([cap - rem * E, 1])
            need -= placed
        if need:
            return False
        free = sorted([g for g in free if g[1] > 0] + new, reverse=True)
    return True

def zeta(a, al):
    return sum(D ** al for D in a)

def criterion(a, b):
    """min over alpha in [1, 60] of log zeta_a - log zeta_b, and the max test."""
    grid = [1 + 0.01 * k for k in range(0, 5901)]
    m = min(math.log(zeta(a, al)) - math.log(zeta(b, al)) for al in grid)
    return m, max(a) >= max(b)

random.seed(1)
bad = 0
for trial in range(400):
    a = [random.randint(1, 7) for _ in range(random.randint(1, 3))]
    b = [random.randint(1, 7) for _ in range(random.randint(1, 4))]
    m, mx = criterion(a, b)
    packs = [ffd(power(a, n), power(b, n)) for n in range(1, 7)]
    packs_slack = [ffd(power(a, n), power(b, n), slack=2 ** max(1, n // 3)) for n in range(1, 7)]
    if (m < -1e-9 or not mx) and (any(packs)):
        bad += 1; print("VIOLATION of necessity", a, b, m, packs)
    if m > 0.02 and mx and not any(packs_slack):
        print("criterion holds strictly but FFD with slack fails up to n=6:", a, b, round(m, 3))
print("necessity violations:", bad)
for a, b in [([5], [3, 4]), ([7, 6], [4, 4, 4]), ([6, 6], [4, 4, 4]), ([3, 3], [4, 1, 1])]:
    print(a, b, criterion(a, b), [ffd(power(a, n), power(b, n)) for n in range(1, 7)])
