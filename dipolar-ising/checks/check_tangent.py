"""Certified mixed Fourier coefficient for d=2, p=3.

Usage: python check_tangent.py (requires python-flint).
The integral is split at t=1. The direct theta series is used above
one and the Poisson-transformed series below one. Each term after
squaring integrates to an upper incomplete gamma function. Uniform
geometric estimates enclose all discarded products.
"""

from flint import arb, ctx

ctx.dps = 80
one_half = arb(1) / 2
pi = arb.pi()


def upper_tail_integral(power, rate):
    """Integral of u**power * exp(-rate*u) on [1,infinity), integer power."""
    term = 1 / rate
    total = term
    for multiplier in range(power, 0, -1):
        term *= multiplier / rate
        total += term
    return (-rate).exp() * total


def direct_integral(max_frequency):
    """Integral of sqrt(t) * b'(t)**2, b(t)=theta_t(pi), on [1,infinity)."""
    total = arb(0)
    for n in range(1, max_frequency + 1):
        for m in range(1, max_frequency + 1):
            rate = arb(n * n + m * m)
            sign = (-1) ** (n + m)
            total += (
                4 * sign * (n * m) ** 2 * rate.gamma_upper(3 * one_half) / rate ** (3 * one_half)
            )

    first_omitted = max_frequency + 1
    assert 4 * arb(-3).exp() < one_half
    # Even the full absolute sum is bounded by 4*exp(-t).
    # The same bound holds for the truncation.
    # The omitted series is <= 4*M**2*exp(-M**2*t).
    # Product of the sum and error bounds, then sqrt(t) <= t.
    rate = arb(first_omitted**2 + 1)
    error = 32 * first_omitted**2 * upper_tail_integral(1, rate)
    return total + arb(0, error), error


def poisson_integral(number_frequencies):
    """Integral of sqrt(t) * b'(t)**2, b(t)=theta_t(pi), on (0,1]."""

    def frequency_square(index):
        return (pi * (index + one_half)) ** 2

    frequencies = [frequency_square(index) for index in range(number_frequencies)]
    total = arb(0)
    for b in frequencies:
        for c in frequencies:
            rate = b + c
            total += (
                b * c * rate.gamma_upper(7 * one_half) / rate ** (7 * one_half)
                - rate.gamma_upper(5 * one_half) / (2 * rate ** (3 * one_half))
                + rate.gamma_upper(3 * one_half) / (4 * rate ** (3 * one_half))
            )
    total *= 4 * pi

    first = frequencies[0]
    first_omitted = frequency_square(number_frequencies)
    assert 9 * (-2 * pi**2).exp() < one_half
    # At u=1/t>=1 the full exponential sum is bounded by the
    # geometric majorant 2*b_0*exp(-b_0*u), and the omitted terms
    # by the analogous majorant starting at the first omitted b.
    # After multiplication and substitution the weight is u**(5/2).
    # Bound it by u**3.
    error = 32 * pi * first * first_omitted * upper_tail_integral(3, first + first_omitted)
    return total + arb(0, error), error


def main():
    direct, direct_error = direct_integral(10)
    poisson, poisson_error = poisson_integral(3)
    coefficient = (direct + poisson) / (8 * (3 * one_half).gamma())
    print(f"Integral on [1,infinity)   {direct}")
    print(f"Integral on (0,1]          {poisson}")
    print(f"Bound on direct tail       {direct_error}")
    print(f"Bound on transformed tail  {poisson_error}")
    print(f"gamma                       {coefficient}")
    print(f"4 gamma                     {4 * coefficient}")
    assert coefficient.rad() < arb("1e-46")


if __name__ == "__main__":
    main()
