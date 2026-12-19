"""Exact bounds linking the uniform Hermite lemmas to check_dipolar.py."""

from fractions import Fraction as Q
from math import factorial

mass = Q("0.335")
m_min = Q(5, 2)
m_ref = Q(513, 2)
s = 10**8
subdivisions = 2048

# Elementary endpoint margins for a certified Fourier quadrant.
pi_lo, pi_hi = Q("3.14159"), Q(22, 7)
sqrt2_hi = Q("1.41422")
assert sqrt2_hi**2 > 2
assert Q("2.6") - pi_hi * sqrt2_hi / 2 - Q("0.0003") / 2 - mass * Q(3, 4) - Q(".022") / (
    16 * m_min**3
) > Q(".12")
high_axis = Q(7, 2)
assert (
    pi_lo * high_axis * (2 - sqrt2_hi) - Q(".022") * high_axis**4 / m_min**3 > Q("2.68") + 9 * mass
)
assert 8 < pi_lo * Q(7, 2)

# This exact Taylor sum gives e^6>400, needed for the simpler alias envelope.
assert sum(Q(6**j, factorial(j)) for j in range(21)) > 400
p_min = 5
assert 30 * p_min**2 * 40 * Q(1, 400) ** p_min < Q("0.000001")
assert (Q(p_min + 1, p_min) ** 2) / 400 < 1
assert Q(5, 2) * (2 * 2 + 6) * 40 * Q(400, 399) * Q(1, 400) ** 3 < Q(".00002")
assert 6 * Q(5, 2) * 40 * Q(400, 399) * Q(1, 400) ** 3 < Q(".00001")

# Reference-width penalties in check_dipolar.py. First compare actual and reference
# A against the same integral, then pay the reference's finite alias cushion.
axis8 = (26 + Q(8**2, 6)) / (2 * m_ref) ** 2
assert 2 * axis8 + Q(1, 10**6) < Q(".00030")


def midpoint(x):
    return (72 + 16 * (Q(17, 8) * x + 6) + Q(53, 32) * x * x + Q(37, 8) * x + Q(13, 4)) / (
        24 * m_ref * m_ref
    )


omitted_midpoint_mass = 6 / m_ref**2  # w(z)<=8z, B<=6 over [0,1/(2m)].
assert Q(".0083") + midpoint(8) + omitted_midpoint_mass < Q(".009")
assert Q(".0015") + midpoint(0) + omitted_midpoint_mass < Q(".009")
assert Q(801, 100) / (2 * m_ref) ** 2 < Q(".00004")

# Interpolation comparison-function curvatures, excluding the angle function.
assert Q("2.5") + 2 * Q(".0003") < 3
assert Q(5, 6) + mass * (Q(9, 2) + 3) + 2 * Q(".022") / m_min**3 < 6
assert Q(5, 6) + 3 * mass + 4 / Q(8) ** 3 < 6
assert pi_hi < 4
assert Q(s, 8 * subdivisions**2) + 3 < 8
assert 10 * s * s < 2**62

print("All exact uniform-to-grid connectors pass.")
