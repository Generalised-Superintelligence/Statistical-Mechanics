"""Rational margins in the nonzero-field and corner corollaries (p=3)."""

from fractions import Fraction as Q
from math import factorial


# Hyperbolic and circular bounds with Taylor tails.
def cosh_upper(x):
    a = sum(x ** (2 * j) / factorial(2 * j) for j in range(8))
    return a + x**16 / factorial(16) / (1 - x * x / (17 * 18))


assert (cosh_upper(Q(1)) + cosh_upper(Q(1, 5))) ** 2 < 7
assert cosh_upper(Q(2, 5)) - 1 < Q(2, 5) ** 2  # (cosh t-1)/t^2 is increasing
assert 1 - Q(9, 10) ** 2 / 6 >= Q(".865")
assert 84 * (1 + Q(6**2, 2)) < 1600
for lower, num in ((6, 2 / Q(".865")), (8, Q(22, 7))):
    # (1+x^2/2)/(x-3.5)^2 decreases for x>3.5.
    assert 84 * (1 + Q(lower**2, 2)) * (num / (lower - Q(7, 2))) ** 2 < 1400
assert 2 / (800 * Q(5, 2) ** 3) < Q(".0023")
# Alias upper in 2 sum_{j>=0} K_+((2j+1)h), after multiplication by h^2.
# h^2/400^h decreases for h>=2.
assert Q(22, 7) ** 2 / 2 + Q(80 * 4, 400**2) / (1 - Q(1, 400**4)) < 5
# The far-field comparison uses the shorter frequency y/m.
pi_lo = Q("3.14159")
pi_hi = Q("3.14160")
r = Q("1.41422")
assert pi_lo * (2 - r) - Q(".022") * pi_hi**3 > Q("1.15")
assert pi_lo * Q(7, 2) * (2 - r) - Q(".022") * Q(7, 2) ** 4 / Q(5, 2) ** 3 - Q("2.68") - 9 * Q(
    ".335"
) > Q(".4")
assert Q(".07") * (Q("5.695") + Q(".4")) / Q("1.15") < Q(".4")
assert Q(".01") * Q("2.5") / Q("3.5") ** 2 > Q(".002")
assert Q("2.6") - pi_hi * r / 2 - Q(".001") / 2 - (
    Q(".335") * 12 + Q(".022") / Q(5, 2) ** 3
) / 16 > Q(".1")

# Direct count of all lags in one period for the two trial words.
for h in range(2, 257):
    mask = (1 << (2 * h)) - 1
    for extra in (0, 1):
        word = (1 << (h + extra)) - 1
        for n in range(2 * h):
            moved = ((word << n) | (word >> (2 * h - n))) & mask
            assert (word ^ moved).bit_count() == 2 * min(n, 2 * h - n, h - extra)
print("Field and corner constants passed. Trial autocorrelations checked for h=2,...,256.")
