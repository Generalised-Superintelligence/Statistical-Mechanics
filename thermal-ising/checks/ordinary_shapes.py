"""Exhaustive integer enumeration of compressed finite defects at the 1-2 stripe tie.

One bit per flipped site, low bit = smallest x. Rows orthogonal to the bands.
Scores multiplied by 800: 0.69*N + 0.08125*M + 0.15*D.
No numerical packages or external data.
"""

from collections import Counter

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SIZE = 10
SCORE = 1920  # 2.4 * 800
MD = 12  # D=14 would cost 1680+260>1920
D_WEIGHT = 120
TRIANGLE = 65
NEAREST = 276  # applied to 2N


def check(h, offset):
    signs = [(-1) ** ((x + offset) // h) for x in range(-2, SIZE + 2)]
    masks = range(1 << SIZE)
    rows = []
    derivatives = []
    for r in masks:
        # Use indices 0..SIZE+3 for x=-2..SIZE+1. No exterior changes.
        g = [0] * 2 + [signs[x + 2] * ((r >> x) & 1) for x in range(SIZE)] + [0] * 2
        rows.append(tuple(a - 2 * b for a, b in zip(signs, g)))
        derivatives.append(tuple(x - y for x, y in zip(g[1:], g)))

    # The sum of absolute remaining increments to get back to the zero
    # derivative is a lower bound on the sum of the integer squares.
    terminal = [sum(map(abs, v)) for v in derivatives]
    mixed = [sum(x * x for x in d) for d in derivatives]
    pool = [r for r in masks if terminal[r] <= MD // 2]
    next_row = {}
    for top in pool:
        vals = []
        for bottom in pool:
            d = sum((x - y) ** 2 for x, y in zip(derivatives[top], derivatives[bottom]))
            if terminal[top] + d + terminal[bottom] <= MD:
                vals.append((bottom, d))
        next_row[top] = sorted(vals, key=lambda b: b[1] + terminal[b[0]])

    def cost(a, b, c):
        upper, center, lower = rows[a], rows[b], rows[c]
        score = 0
        for x in range(1, SIZE + 3):
            s = center[x]
            like = (s == upper[x]) + (s == lower[x]) + (s == center[x - 1]) + (s == center[x + 1])
            score += NEAREST * ((like - 2) * (like - 3) // 2)
        for i in range(SIZE + 2):
            j, k = i + 1, i + 2
            score += TRIANGLE * (
                (upper[i] == lower[j] == center[k])
                + (upper[k] == lower[j] == center[i])
                + (lower[i] == upper[j] == center[k])
                + (lower[k] == upper[j] == center[i])
            )
        return score

    assert cost(0, 0, 0) == 0
    counts = Counter()
    out = set()

    def search(prefix, a, b, d, score):
        if b and (6 <= d + mixed[b] <= MD):
            total = score + D_WEIGHT * mixed[b] + cost(a, b, 0) + cost(b, 0, 0)
            if total <= SCORE:
                occupied = 0
                for item in prefix:
                    occupied |= item
                if occupied & 1 and "00" not in bin(occupied)[2:]:
                    out.add(prefix)
        if len(prefix) >= SIZE:
            return
        for row, add in next_row[b]:
            if d + add + terminal[row] > MD or score + D_WEIGHT * (add + terminal[row]) > SCORE:
                break
            if row == b and (row == 0 or row == a):
                continue
            updated = score + D_WEIGHT * add + cost(a, b, row)
            if updated + D_WEIGHT * terminal[row] > SCORE:
                continue
            counts[len(prefix) + 1] += 1
            search(prefix + (row,), b, row, d + add, updated)

    search((), 0, 0, 0, 0)
    print(f"h={h}, origin={offset}. Prefixes {sum(counts.values())}, survivors {len(out)}")
    print(sorted(out))
    return out


if __name__ == "__main__":
    diag = {(1, 2), (1, 1, 2), (1, 2, 2)}
    diag.update([row[::-1] for row in diag])
    assert check(1, 0) == diag
    assert check(2, 0) == {(3, 4), (4, 3)}
    assert check(2, 1) == diag | {(1, 6), (6, 1), (6, 9, 9, 6)}
    print("All 17 compressed shapes agree with the classification.")
