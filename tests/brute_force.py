"""Check the theorems by playing the games, without using Lean.

Run with `python3 tests/brute_force.py`. It needs no packages and takes a few seconds.
"""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt


def options(x, y, low):
    """Positions reached by subtracting a positive multiple of one number from the other."""
    if x == 0 or y == 0:
        return []
    return [(x, z) for z in range(y - x, low - 1, -x)] + [(z, y) for z in range(x - y, low - 1, -y)]


def mex(values):
    n = 0
    while n in values:
        n += 1
    return n


N, M = 200, 9
grundy, win, win0 = {}, {}, {}
for total in range(2 * N + 1):
    for x in range(max(0, total - N), min(N, total) + 1):
        y = total - x
        win0[x, y] = any(not win0[q] for q in options(x, y, 0))
        if x and y:
            grundy[x, y] = mex({grundy[q] for q in options(x, y, 1)})
            win[x, y] = any(not win[q] for q in options(x, y, 1))


def exceeds(a, b):
    """Whether b > phi * a, in integers: floor(phi * a) = (a + isqrt(5 a^2)) // 2."""
    return b > (a + isqrt(5 * a * a)) // 2


def floor_formula(x, y):
    """The largest n with n <= |y/x - x/y|, without division."""
    d, n = abs(y * y - x * x), 0
    while (n + 1) * x * y <= d:
        n += 1
    return n


for (x, y), g in grundy.items():
    a, b = min(x, y), max(x, y)
    assert g == (b * b - a * a) // (x * y) == floor_formula(x, y), (x, y)
    assert win[x, y] == (g != 0) == exceeds(a, b), (x, y)
    assert win0[x, y] == (x == y or exceeds(a, b)), (x, y)


@cache
def sum_wins(games):
    return any(
        not sum_wins(tuple(sorted(games[:i] + (q,) + games[i + 1:])))
        for i, p in enumerate(games)
        for q in options(*p, 1)
    )


small = [(x, y) for x in range(1, M + 1) for y in range(1, M + 1)]
pairs = list(combinations_with_replacement(small, 2))
triples = list(combinations_with_replacement([p for p in small if max(p) <= 5], 3))
for games in pairs + triples:
    total = 0
    for p in games:
        total ^= grundy[p]
    assert sum_wins(games) == (total != 0), games

print(f"{len(grundy)} positions, {len(pairs)} pairs and {len(triples)} triples of games: all agree")
