"""Arb proof certificate for the p=3 mixed kernel on [0, pi]^2."""

from math import comb
from fractions import Fraction
from flint import arb, ctx

ctx.dps = 60
NEAR = 12
BASE = 500
TOTAL = 104
q = Fraction(71, 100)
num = TOTAL + 1
# Fourth derivatives of the omitted norm Taylor terms are bounded
# by 4 n^4 (sqrt(.5))^(n-4), for each near image with centre norm >=1.
first = 4 * num**4 * q ** (num - 4)
ratio = q * Fraction(num + 1, num) ** 4
assert ratio < 1 and q * q > Fraction(1, 2)
near_tail = ((2 * NEAR + 1) ** 2 - 1) * first / (1 - ratio)


def rational(x):
    f = Fraction(x)
    return arb(f.numerator) / f.denominator


def table(m, n, max_degree):
    """Coefficients of sqrt((m+u)^2+(n+v)^2)."""
    r = m * m + n * n
    c = [[arb(0) for _ in range(max_degree + 1 - j)] for j in range(max_degree + 1)]
    c[0][0] = arb(r).sqrt()
    for j in range(max_degree):
        u = (1 - 2 * j) * n * c[j][0]
        if j:
            u += (2 - j) * c[j - 1][0]
        c[j + 1][0] = u / ((j + 1) * r)
    for j in range(max_degree + 1):
        for i in range(max_degree - j):
            u = (1 - 2 * i) * m * c[j][i]
            if i:
                u += (2 - i) * c[j][i - 1]
            if j:
                u -= 2 * n * (i + 1) * c[j - 1][i + 1]
            if j >= 2:
                u -= (i + 1) * c[j - 2][i + 1]
            c[j][i + 1] = u / ((i + 1) * r)
    return c


d = (TOTAL - 4) // 2
poly = [[arb(0) for _ in range(d + 1)] for _ in range(d + 1)]
for m in range(NEAR + 1):
    for n in range(NEAR + 1):
        if m == n == 0:
            continue
        mult = (1 + int(m > 0)) * (1 + int(n > 0))
        c = table(m, n, TOTAL)
        for j in range(d + 1):
            for i in range(d + 1 - j):
                poly[j][i] += (4 * mult) * c[2 * j + 2][2 * i + 2] / (1 << (2 * i + 2 * j))

# Convert both variables to the Bernstein basis on [0,1].
change = [[rational(Fraction(comb(k, i), comb(d, i))) for i in range(k + 1)] for k in range(d + 1)]
first_basis = [
    [sum((poly[j][i] * change[k][i] for i in range(k + 1)), arb(0)) for k in range(d + 1)]
    for j in range(d + 1)
]
bernstein = [
    [sum((first_basis[j][i] * change[k][j] for j in range(k + 1)), arb(0)) for i in range(d + 1)]
    for k in range(d + 1)
]
endpoints = [x.upper() for row in bernstein for x in row]
assert all(x.is_exact() for x in endpoints)
poly_upper = max(endpoints)

# Add far images at their lattice centres and bound the tail analytically.
far0 = arb(0)
for m in range(BASE + 1):
    for n in range(BASE + 1):
        if max(m, n) <= NEAR:
            continue
        r = m * m + n * n
        mult = (1 + int(m > 0)) * (1 + int(n > 0))
        far0 += mult * (2 - 15 * rational(Fraction(m * m * n * n, r * r))) / (r * arb(r).sqrt())
far0_tail = Fraction(16, BASE)
# Each pure second derivative of D = partial_xxyy(norm) is at most
# 62 |r|^-5. The triangular displacement law is centred, E s²=1/6.
# After two separate one-variable Taylor expansions this bounds all
# far displacements. max-norm shell k contains 8k images.
t = NEAR - Fraction(1, 2)
far_shift = Fraction(62, 24) * 8 * (1 / (3 * t**3) + 1 / (8 * t**4))

upper = poly_upper + far0 + rational(near_tail + far0_tail + far_shift)
print("near polynomial upper:", poly_upper)
print("near degree tail:", float(near_tail))
print("far centred sum:", far0)
print("far centred tail:", float(far0_tail))
print("far displacement bound:", float(far_shift))
print("uniform normalized bound:", upper)
C = upper / (32 * arb.pi() ** 2)
print("C upper:", C)
assert upper < 32 * arb.pi() ** 2 * rational(Fraction(7, 320))

# The h=3 excitation estimate keeps one more term of the same certificate.
# U V has coefficients (i/d)(j/d) at degree d in each variable.
tail = far0 + rational(near_tail + far0_tail + far_shift)
for j, row in enumerate(bernstein):
    for i, entry in enumerate(row):
        limit = arb(22) / 1000 - arb(48) * i * j / (10000 * d * d)
        assert entry + tail < 32 * arb.pi() ** 2 * limit
print("Bilinear correction for the width-three excitation check passed.")
