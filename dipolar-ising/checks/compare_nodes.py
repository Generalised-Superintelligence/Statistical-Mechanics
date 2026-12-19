"""Every finite principal Hermite coefficient by the two exact enclosures.

Appendix C uses elementary partial fractions. Section 14 uses the beta integral
and an alternating expansion. The intercept in coefficients() already includes
an alias allowance. Directly reassemble the principal intercept before comparing.
"""

import elementary as integer
import check_dipolar as analytic
from flint import arb, ctx

ctx.dps = 56


def agree(value, interval):
    u = arb(interval.x) / integer.P
    r = arb(interval.r) / integer.P
    return value.overlaps(u + arb(0, r))


def main():
    count = 0
    for h in range(2, 257):
        expected, _, _ = analytic.coefficients(h)
        got, intercept = integer.hermite(h)
        for n in range(1, 2 * h + 1):
            assert agree(expected[n], got[n]), (h, n)
            count += 1
        v = (
            arb(2 * h + 1)
            / 2
            * (2 * (analytic.pure_D(h + 1) - analytic.pure_D(h)) - 4 * sum(expected[h + 1 :]))
        )
        assert agree(v, intercept), h
    print("Overlapping enclosures for", count, "principal coefficients and 255 intercepts.")


if __name__ == "__main__":
    main()
