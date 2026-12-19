"""Exact arithmetic for the uniform Hermite discretization constants."""

from fractions import Fraction as F

# Smallest allowed m=h+1/2, hence largest epsilon.
m = F(513, 2)
eps = 1 / (2 * m)

# Integrals of the regular product-derivative bounds, followed by the kink.
variation_at_zero = F(400, 27) + 4 + 9 + F(9, 2) + 2
assert variation_at_zero < 35

# Alias tails bounded using e^z >= z^4/4! and e^z >= z^2/2.
alias_A = F(720, 1) / m * 24 / (3 * m) ** 4
alias_d = F(32, 1) / m**2 * 2 / (6 * m) ** 2
assert alias_A < eps**2 / 100 and alias_d < eps**2 / 100

# Dimensionless coefficients with the monotone envelope in epsilon.
dimensionless_A = F(35, 2) + F(33, 4) / (1 - eps) ** 2 + F(1, 100)
assert dimensionless_A < 26
error_A8 = (26 + F(8**2, 6)) * eps**2
error_A35 = (26 + F(7, 2) ** 2 / 6) * eps**2
error_d = F(801, 100) * eps**2
assert error_A8 < F(14, 100000)
assert error_A35 < F(11, 100000)
assert error_d < F(31, 1000000)
print("A_m uniform error to x=8:  ", float(error_A8))
print("A_m uniform error to x=3.5:", float(error_A35))
print("d_m(0) error:             ", float(error_d))
