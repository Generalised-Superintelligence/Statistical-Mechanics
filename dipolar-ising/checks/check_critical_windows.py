"""Critical energy versus window mismatch. Arb enclosures and integer challenges.

Independently sum Ewald coefficients and check every periodic 4-by-4 array
and two longer rectangles against the affine bounds in Appendix F.
"""

from fractions import Fraction as F
from math import factorial
from flint import arb as A, ctx
import numpy as np
from phase_table import terms
from check_ewald import image_kernel, trial_energies

ctx.dps = 112
D, star = terms(A(3), True, N=80, M=42)
limit = 40
energy = [None] + [2 * (star - D(i)) / i for i in range(1, limit + 2)]
cross = [None] + [(i + 1) * D(i) - i * D(i + 1) for i in range(1, limit + 1)]
slope = [None] + [2 * (star - z) for z in cross[1:]]
offset = [None] + [2 * (D(i) - D(i + 1)) for i in range(1, limit + 1)]
assert sum(F(314, 100) ** i / factorial(i) for i in range(13)) > 22
assert 4 * F(".441") * 6 / 22**2 < F(".022")
assert star < A(".441") and energy[1] > A(".025") and slope[1] < A(".051")
assert A(".0585") - A(".051") / 4 > A(".051") / 4
for i in range(1, limit + 1):
    assert slope[i] > 0 and offset[i] < 0 and energy[i] > energy[i + 1] > 0
    assert (energy[i] - offset[i] - slope[i] / i).contains(0)
    assert (energy[i + 1] - offset[i] - slope[i] / (i + 1)).contains(0)
    for j in range(1, limit + 2):
        if j != i and j != i + 1:
            assert energy[j] > offset[i] + slope[i] / j
    if i in (1, 2, 3, 6, 10, 20, 30, 40):
        print("Critical checkerboard cost", i, energy[i].str(22))
assert abs(energy[10] - A("1.04411117998913343e-16")) < A("1e-33")
assert abs(energy[20] - A("4.49438854142127904e-31")) < A("1e-48")
for i, x in enumerate(trial_energies(7), 1):
    assert (x - cross[i]).contains(0) and (x - cross[i]).rad() < A("1e-45")


def check(w, h):
    n = w * h
    assert n <= 18 and w % 2 == 0 and h % 2 == 0
    codes = np.arange(1 << n, dtype=np.int64)
    arr = (1 - 2 * ((codes[:, None] >> np.arange(n)) & 1)).reshape(-1, w, h)

    def move(i, j):
        return np.roll(arr, (-i, -j), axis=(1, 2))

    def count(z):
        return z.sum(axis=(1, 2), dtype=np.int64)

    p = arr + move(1, 0) + move(0, 1) + move(1, 1)
    ex, ey = arr != move(1, 0), arr != move(0, 1)
    # A width-one stripe, constant along x, alternating along y.
    uniform_x = sum((j % 2) << (i * h + j) for i in range(w) for j in range(h))
    S = 10**14
    score = np.zeros(len(codes), dtype=np.int64)
    total = 0
    for i in range(w):
        for j in range(h):
            if i == j == 0:
                continue
            weight = image_kernel(w, h, min(i, w - i), min(j, h - j))
            if min(i, w - i) + min(j, h - j) == 1:
                weight -= star * (2 if (w if i else h) == 2 else 1)
            term = int((weight * S + A(".5")).floor().unique_fmpz())
            assert abs(weight * S - term) <= A(".5")
            total += abs(term) * n
            score += count(arr * move(i, j)) * term
    assert 2 * total < 2**62
    delta = score - score[uniform_x]

    # Exact attaining checkerboards in either direction.
    def attaining(k):
        out = set()
        for a, b in [(w, h), (h, w)]:
            if a % (2 * k):
                continue
            for f in range(2 * k):
                for swap in [False, True]:
                    if (a, b) != ((h, w) if swap else (w, h)):
                        continue
                    out.add(
                        sum(
                            (((x + f) // k + y) % 2) << ((y * h + x) if swap else (x * h + y))
                            for x in range(a)
                            for y in range(b)
                        )
                    )
        return out

    for R in range(2, 7):
        k = R - 1
        # A window is one of the two stripe orientations, with either sign.
        goodx = np.ones_like(arr, dtype=bool)
        goody = goodx.copy()
        for i in range(R):
            for j in range(R):
                z = move(i, j) * arr
                goodx &= z == (-1) ** j
                goody &= z == (-1) ** i
        bad = count(~(goodx | goody))
        skew = count(ex) + count(ey) - n
        assert (bad <= k * skew + k * k * (count(p * p) // 4)).all()
        # Compare both endpoints of the exchange interval. The energy
        # and each supporting line are affine throughout the interval.
        for shift in (A(0), 1 / (800 * A(k))):
            tilted = 4 * S * shift
            rate = int((tilted + A(".5")).floor().unique_fmpz())
            assert abs(rate - tilted) <= A(".5")
            adjusted = delta + rate * skew
            for j in range(k, 8):
                cuts = [
                    2 * S * (offset[j] * n + (slope[j] + 2 * shift) * t / k) for t in range(n + 1)
                ]
                low = [int(z.lower().floor().unique_fmpz()) for z in cuts]
                high = [int(z.upper().ceil().unique_fmpz()) for z in cuts]
                err = n * n
                lower = adjusted - np.array(high, dtype=np.int64)[bad] - err
                upper = adjusted - np.array(low, dtype=np.int64)[bad] + err
                assert upper.min() >= 0
                # For j <= 4 the enclosures separate the ties from all
                # other arrays, even at the second endpoint.
                if j <= 4:
                    exact = attaining(j) | attaining(j + 1)
                    assert all(0 <= int(upper[t]) and int(lower[t]) <= 0 for t in exact)
                    assert set(map(int, np.flatnonzero(lower <= 0))) == exact
    print(f"{w} x {h} checked {1<<n} arrays at both exchange endpoints, sizes 2 through 6.")


if __name__ == "__main__":
    for pair in ((4, 4), (6, 2), (8, 2)):
        check(*pair)
    print("All critical-window challengers passed.")
