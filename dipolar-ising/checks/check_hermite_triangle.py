"""Exact algebra spot checks for the Hermite/triangle reduction.

The proof is in Sections 6 and 7 of the dipolar paper. This checks factors
independently on geometric kernels with exact rational arithmetic.
"""

from fractions import Fraction


def distance(n, h):
    return min(n % (2 * h), -n % (2 * h))


def D(h, q):
    return sum(q**n * distance(n, h) for n in range(1, 2 * h + 1)) / (1 - q ** (2 * h))


def coefficients(h, q):
    def sh(n):
        return (q ** (-n) - q**n) / 2

    def ch(n):
        return (q ** (-n) + q**n) / 2

    W = (1 + ch(h)) * (1 + ch(h + 1))
    dh, dh1 = D(h, q), D(h + 1, q)
    J = (h + 1) * dh - h * dh1
    gain = 2 * (dh1 - dh)
    terms = {1: Fraction(1, 2), h: 1, h + 1: 1, 2 * h + 1: Fraction(1, 2)}
    H = [sum(w * sh(k) for k, w in terms.items()) / W / 2 - Fraction(1, 2) + J + gain - q / (1 - q)]
    for n in range(1, 2 * h + 1):
        H.append(sum(w * sh(k - n) for k, w in terms.items() if k > n) / W)
    H[1] -= J
    return H


def projected_q(h, H):
    Q = [Fraction(0)] * (2 * h + 1)
    splits = []
    for n in range(h + 1, 2 * h + 1):
        b = h - (2 * h - n) // 4
        a = n - b
        splits.append((n, a, b))
        for i in (0, a, b, n):
            Q[i] += H[n]
        for width in (h, h + 1):
            assert sum(distance(i, width) for i in (a, b, n)) == 2 * width
    for j in range(2, h + 1):
        v = sum(H[j : h + 1]) - sum(H[n] * ((a >= j) + (b >= j)) for n, a, b in splits)
        for k, sign in ((0, 1), (1, -1), (j - 1, -1), (j, 1)):
            Q[k] += sign * v
    return Q


if __name__ == "__main__":
    for q in (Fraction(1, 30), Fraction(1, 3), Fraction(1, 2), Fraction(17, 20)):
        for h in range(2, 33):
            H = coefficients(h, q)
            for width in (h, h + 1):
                assert (
                    sum(
                        weight * (1 - Fraction(2 * distance(i, width), width))
                        for i, weight in enumerate(H)
                    )
                    == 0
                )
            Q = projected_q(h, H)
            assert Q == H
    print("Exact geometric kernels: harmonic factors, axial projection,")
    print("constant and cos(x) all agree in 124 independent rational tests.")
