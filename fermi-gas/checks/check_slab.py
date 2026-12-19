"""An absolute-coefficient check from a separate one-dimensional slab calculation."""

import argparse
import numpy as np
from math import ceil, sqrt, log, pi
from scipy.linalg import eigvalsh, svdvals
from check_annulus import interval_rule, spectral_sums
from check_matrix import data, prediction, CUT


def entropy_line(eta, W, mixed, density, method="gram"):
    """Trace normal to the slab, per fixed transverse angular frequency."""
    maxk = sqrt(max(0.0, 1.0 - eta * eta))
    mid = sqrt(max(0.0, CUT * CUT - eta * eta))
    size = 4 * ceil((density * W * maxk + 20) / 4)
    x, wx = interval_rule(0.0, W / 2, size)
    operators = ([], [])
    for side, (a, b) in enumerate(((0.0, mid), (mid, maxk))):
        if a >= b:
            continue
        k, wk = interval_rule(a, b, 4 * ceil((density * W * (b - a) + 20) / 4))
        occ, U = data(np.sqrt(k * k + eta * eta), side, mixed)
        phase = x[:, None] * k[None, :]
        measure = np.sqrt((2 / pi) * wx[:, None] * wk[None, :])
        # Transform from symmetric real Fourier kernel to parity sectors.
        for blocks, trig in zip(operators, (np.cos, np.sin)):
            F = trig(phase) * measure
            for j in range(2 if mixed else 1):
                c = np.sqrt(occ[:, j])[:, None] * U[:, :, j]
                blocks.append(np.vstack([F * c[:, i][None, :] for i in range(2)]))
    obs = np.zeros(4)
    for blocks in operators:
        transfer = np.hstack(blocks)
        if method == "svd":
            lambdas = svdvals(transfer, overwrite_a=True, check_finite=False) ** 2
        else:
            mat = transfer @ transfer.T
            lambdas = eigvalsh(mat.T, overwrite_a=True, check_finite=False)
        assert min(lambdas) >= -1e-9 and max(lambdas) <= 1 + 1e-9
        obs[:3] += spectral_sums(lambdas)
        obs[3] += lambdas.sum()
    return obs


def disk_prediction_from_slab(W, mixed, mean, bulk, jump, density=0.33, points=48):
    # pi times trace per tangential length, using the symmetry in eta.
    y, w = interval_rule(0.0, pi / 2, points)
    values = np.zeros(4)
    for a, b in ((0.0, CUT), (CUT, 1.0)):
        eta = a + (b - a) * np.sin(y) ** 2
        weights = w * (b - a) * np.sin(2 * y)
        for point, weight in zip(eta, weights):
            values += weight * entropy_line(point, W, mixed, density)
    assert abs(values[3] - mean * W) < 5e-8
    return values[:3] - bulk * W + (3 * log(2) - 2 - log(W)) * jump


def main():
    options = argparse.ArgumentParser()
    options.add_argument("--sizes", nargs="+", type=int, default=[16, 32, 64, 128, 256, 512])
    opts = options.parse_args()
    for mixed in (False, True):
        print("\nSmooth mixed occupation" if mixed else "\nPure two-component projection")
        mean, bulk, jump, _ = prediction(mixed)
        for eta in (0.0, 0.21, 0.73):
            v = entropy_line(eta, 16, mixed, 0.33)
            exact = entropy_line(eta, 16, mixed, 0.45, "svd")
            np.testing.assert_allclose(v, exact, atol=1.0e-9, rtol=0)
        print("Three fixed-frequency SVD checks passed.")
        print("Disk area constant via slab. Columns are variance, von Neumann and Renyi 2.")
        for W in opts.sizes:
            estimate = disk_prediction_from_slab(W, mixed, mean, bulk, jump)
            print(f"W={W:4d}", estimate, flush=True)
        refine = disk_prediction_from_slab(W, mixed, mean, bulk, jump, density=0.41, points=96)
        print("Refined at largest W", refine)
        print("Changes from refinement", refine - estimate, flush=True)
    print("Slab particle densities and cross-checks passed.")


if __name__ == "__main__":
    np.set_printoptions(precision=10)
    main()
