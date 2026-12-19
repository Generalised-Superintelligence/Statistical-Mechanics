"""Alternating occupancy of one boundary row in a disk Fermi sea.

We use a strip of depth N with a continuous Bloch momentum along its rim.
Each fiber couples two momenta. The reference is the mean of an empty
and a full last row. No fit of an area constant or of a power law is used.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from math import pi

import numpy as np
from scipy.linalg import block_diag, eigvalsh, toeplitz
from scipy.special import roots_legendre, xlogy
from threadpoolctl import threadpool_limits

ORDERS = (0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 6.0)


def fibers(radius, order):
    # For 0 < k < pi/2 pair k and k-pi. The square-root endpoints
    # of both bands are covered by cosine changes of variable.
    x, weight = roots_legendre(order)
    boundaries = sorted({0.0, pi / 2, min(radius, pi - radius)})
    for a, b in zip(boundaries, boundaries[1:]):
        t = (x + 1) * pi / 2
        momenta = a + (b - a) * np.sin(t / 2) ** 2
        weights = weight * (b - a) * np.sin(t) / 4
        for k, w in zip(momenta, weights):
            fills = np.sqrt(np.maximum(0, radius**2 - np.array([k, pi - k]) ** 2)) / pi
            yield w, *fills


def correction(delta):
    # Log determinant of the compressed scalar symbol on one of two sites,
    # with the linear term subtracted, is log cosh(z * delta / 2).
    x, weights = roots_legendre(288)
    t = (x + 1) * 35
    log_pair = 2 * np.log1p(2 * np.sinh(t * delta / 4) ** 2)
    ans = [delta**2 / 4]
    for a in ORDERS:
        if a == 1:
            val = np.dot(35 * weights, log_pair / (2 * np.sinh(t / 2)) ** 2)
        else:
            val = 0.0
            if not a.is_integer():
                density = (
                    a * np.sin(pi * a) / (2 * pi * (1 - a) * (np.cosh(a * t) + np.cos(pi * a)))
                )
                val += np.dot(35 * weights, log_pair * density)
            for odd in np.arange(1, a, 2):
                theta = pi * (1 - odd / a)
                val += 2 * np.log(np.cos(theta * delta / 2)) / (1 - a)
        ans.append(val)
    return np.array(ans)


def prediction(radius, order):
    return sum(w * correction(g - h) for w, g, h in fibers(radius, order))


def costs(mat):
    vals = eigvalsh(mat, overwrite_a=True, check_finite=False, driver="evd")
    assert np.min(vals) > -1e-10 and np.max(vals) < 1 + 1e-10
    p = np.clip(vals, 0, 1)
    p = np.minimum(p, 1 - p)
    out = [np.sum(p * (1 - p))]
    for a in ORDERS:
        if a == 1:
            val = -np.sum(xlogy(p, p) + (1 - p) * np.log1p(-p))
        else:
            val = np.sum(np.log1p(p**a + np.expm1(a * np.log1p(-p)))) / (1 - a)
        out.append(val)
    return np.array(out)


def fiber_task(data):
    size, w, g, h = data
    mats = [toeplitz(u * np.sinc(u * np.arange(size + 1))) for u in (g, h) if u > 0]
    if not mats:
        return np.zeros(1 + len(ORDERS))
    old = [p[:size, :size] for p in mats]
    v = np.concatenate([p[:size, size] for p in mats]) / np.sqrt(2)
    n = len(v)
    alt = np.empty((n + 1, n + 1), order="F")
    alt[:n, :n] = block_diag(*old)
    alt[-1, :-1] = v
    alt[:-1, -1] = v
    alt[-1, -1] = (g + h) / 2
    ref = sum(costs(a.copy(order="F")) for a in old + mats) / 2
    result = costs(alt) - ref
    # The variance combination is exact at every depth.
    assert abs(result[0] - (g - h) ** 2 / 4) < 3e-10
    return w * result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=float, default=1.9)
    parser.add_argument("--order", type=int, default=64)
    parser.add_argument("--sizes", type=int, nargs="+", default=[12, 36, 96, 256])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not (0 < args.radius < pi and args.order >= 4 and min(args.sizes) > 0):
        parser.error("Use 0 < radius < pi, order >= 4, positive depths.")
    np.set_printoptions(precision=10, linewidth=160, suppress=False)
    with threadpool_limits(limits=1):
        target = prediction(args.radius, 80)
        refined = prediction(args.radius, 112)
        assert np.max(np.abs(target - refined)) < 2e-11
        print("Radius", args.radius, "angles per interval", args.order)
        print("Variance, then entropy orders", ORDERS)
        print("Limit", target)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for size in args.sizes:
                tasks = [(size, *row) for row in fibers(args.radius, args.order)]
                val = sum(pool.map(fiber_task, tasks))
                print("N =", size, "value", val)
                print("Error", val - target, flush=True)
                if args.order >= 32:
                    assert abs(val[0] - target[0]) < 1e-9


if __name__ == "__main__":
    main()
