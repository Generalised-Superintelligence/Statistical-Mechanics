"""Evaluate the established fixed-temperature boundary integral independently."""

from math import pi, log
import numpy as np
from scipy.special import expit, spence
from check_annulus import interval_rule, SLOPES_1D, interval_offsets
from exterior import FERMI, ROOTS, V, energy, edge_sums


def shannon_contribution(values):
    x, y = values[:, None], values[None, :]
    large = np.maximum(x, y)
    d = np.abs(x - y)
    return np.exp(large) * ((-np.expm1(-d)) * spence(np.exp(-d)) - 0.5 * d * d * np.exp(-d))


def fixed(T, n):
    pieces = [-pi / 2, pi / 2]
    for k, v in zip(ROOTS, V):
        pieces.extend(np.arctan(k + np.array([-42, -16, -6, -2, 0, 2, 6, 16, 42]) * T / v))
        step = 84 * T / v
        while step < 0.4:
            pieces.extend(np.arctan([k - step, k + step]))
            step *= 2
    pieces = sorted(set(pieces))
    theta, weights = (
        np.concatenate(z)
        for z in zip(*[interval_rule(a, b, n) for a, b in zip(pieces, pieces[1:])])
    )
    k = np.tan(theta)
    x = energy(k) / T
    p = expit(-x)
    u = -np.logaddexp(0.0, x)
    v = -np.logaddexp(0.0, -x)
    # (dk dl)/(k-l)^2 = (dtheta dphi)/sin(theta-phi)^2.
    # Diagonal values are the continuous extension using the second derivative.
    t = np.sin(theta[:, None] - theta[None, :])
    np.fill_diagonal(t, 1.0)
    deriv = (
        sum(np.prod(k[:, None] - np.delete(ROOTS, i), axis=1) for i in range(4))
        * (1 + k * k)
        / (3 * T)
    )
    dt = p * expit(x)
    c = np.log(1 + (-1 + 1j) * p)

    def integral(U, diag):
        A = U / t**2
        np.fill_diagonal(A, diag)
        return weights @ (A @ weights) / (8 * pi * pi)

    a = integral((p[:, None] - p[None, :]) ** 2, (deriv * dt) ** 2)
    b = integral(shannon_contribution(u) + shannon_contribution(v), 0.5 * deriv**2 * dt)
    z = -1 + 1j
    d = integral(
        -np.real((c[:, None] - c[None, :]) ** 2), -np.real((z * dt * deriv / (1 + z * p)) ** 2)
    )
    return np.array([a, b, d])


def asymptotic(T):
    b = SLOPES_1D
    v = len(FERMI) + edge_sums(FERMI, log)
    return b / 2 * v + 0.25 * (
        len(V) * (interval_offsets() - b * (1 + log(2 * pi))) + b * np.sum(np.log(V / T))
    )


if __name__ == "__main__":
    np.set_printoptions(precision=12)
    print("Boundary per endpoint for the quartic model, variance, von Neumann and Renyi 2.")
    for T in [0.02, 0.01, 0.005, 0.0025, 0.00125, 0.000625, 0.0003125]:
        full = fixed(T, 36)
        refine = fixed(T, 26)
        diff = max(abs(full - refine))
        print(f"T={T:.7f}", full, "residual", full - asymptotic(T), "refinement", diff, flush=True)
        assert diff < 1.0e-8
