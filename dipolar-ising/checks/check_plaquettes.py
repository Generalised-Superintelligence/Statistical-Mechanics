"""Finite challenges to the consequences in Appendices D and E.

Direct, fully periodized energies of every 4 by 4 array via the independent
Ewald routine. The tests use rational couplings on both sides of the regimes.
"""

from itertools import product

import numpy as np
from flint import arb

from check_ewald import image_kernel

S = 10**13
size = 4
N = size * size
ids = np.arange(1 << N, dtype=np.int64)
bits = (ids[:, None] >> np.arange(N)) & 1
spins = (1 - 2 * bits).reshape(-1, size, size)


def shift(x, y):
    return np.roll(spins, (-x, -y), axis=(1, 2))


def corr(x, y):
    return (spins * shift(x, y)).sum(axis=(1, 2))


# The 2L-1 boundary spins and interior plaquette signs recover the array.
faces = spins * shift(1, 0) * shift(0, 1) * shift(1, 1)
odd = (faces < 0).sum(axis=(1, 2))
record = np.concatenate(
    (spins[:, 0, :], spins[:, 1:, 0], faces[:, :-1, :-1].reshape(-1, 9)), axis=1
)
assert np.array_equal(np.sort((record < 0) @ (1 << np.arange(N))), ids)
assert odd.max() == N and np.count_nonzero(odd == 0) == 2 ** (2 * size - 1)


def target(kind, g):
    checker = kind[0] == "C"
    h = int(kind[1])
    ans = set()
    x, y = np.indices((size, size))
    for swap in range(1 if g else 2):
        a, b = (x, y) if not swap else (y, x)
        for j in range(2 * h):
            word = b + (a + j) // h if checker else (b + j) // h
            ans.add(int((word.flatten() % 2) @ (1 << np.arange(N))))
    return ans


def main():
    # Twice the energy times the area. The omitted self images are constants.
    core = np.zeros(1 << N, dtype=np.int64)
    budget = 0
    for x, y in product(range(size), repeat=2):
        if x == y == 0:
            continue
        k = image_kernel(size, size, min(x, size - x), min(y, size - y))
        v = int((k * S + arb("0.5")).floor().unique_fmpz())
        assert abs(k * S - v) < arb("0.5")
        core += v * corr(x, y)
        budget += abs(v) * N
    assert budget + 2 * 10 * S * N < 2**61
    # Difference between two rounded scores has error below N*(N-1).
    err = N * (N - 1)
    cx, cy, cp, cm = (corr(x, y) for x, y in ((1, 0), (0, 1), (1, 1), (1, -1)))
    tests = 0
    for g, u, v in (
        (0, 0, 0),
        (0, 100, 500),
        (2000, 0, 0),
        (0, -9, -9),
        (2000, -2000, 0),
        (2100, -2109, 1000),
        (3500, -1200, -2310),
        (500, 2500, 5700),
    ):
        eta = g + u + v
        assert g >= 0 and eta > -20 and g + min(u, v) > -10
        for t, phase in (
            (-2000 - eta, "C1"),
            (4280 - eta, "C2"),
            (8500, "S1"),
            (15000 + eta, "S2"),
        ):
            assert abs(t + g) + abs(t - g) + abs(u) + abs(v) < 100000
            scaled = 2 * (S // 10000)
            e = core + scaled * (-(t + g) * cx - (t - g) * cy + u * cp + v * cm)
            gap = e - e.min()
            near = set(map(int, np.flatnonzero(gap <= err)))
            assert near == target(phase, g), (g, u, v, t, phase)
            assert np.all(odd[list(near)] == 0)
            # All the target states have the same energy by translations,
            # and, for the two orientations when g=0, by axial symmetry of
            # the dipolar sum and identical products on both diagonals.
            if (g, u, v) == (0, 0, 0):
                mask = odd > 0
                assert np.all(gap[mask] - err >= (2 * S // 500) * odd[mask])
            tests += 1
    print("4 by 4 decoding is injective on 65,536 arrays.")
    print(tests, "periodized parameter tests passed against all arrays.")


if __name__ == "__main__":
    main()
