"""Finite tests of the replica argument. The proof is analytic.

Exact diagonalization checks every swap mask on two small systems. A planar
line process with a common random intensity supplies an independent average
over masks. A separate test checks the positive kernel and its diagonal
repair in several dimensions.
"""

import argparse
from itertools import combinations

import numpy as np
from scipy.linalg import eigh
from scipy.spatial.distance import cdist


def masks(points, rate):
    """Exact sign law for isotropic lines with exponential mixing.

    Integrate the projection gap between each pair of adjacent sites over
    every interval of constant projection order. The parity of each subset is a character of the sign group.
    Average over the common intensity first, then invert the characters.
    """
    n = len(points)
    cut = [0.0, np.pi]
    for i, j in combinations(range(n), 2):
        x, y = points[j] - points[i]
        cut.append(np.arctan2(x, -y) % np.pi)
    cut = np.unique(cut)
    intensities = np.zeros(1 << n)
    for lo, hi in zip(cut[:-1], cut[1:]):
        mid = (lo + hi) / 2
        order = np.argsort(points @ [np.cos(mid), np.sin(mid)])
        integral = np.array([np.sin(hi) - np.sin(lo), np.cos(lo) - np.cos(hi)])
        mask = 0
        for i, j in zip(order, order[1:]):
            mask |= 1 << i
            intensities[mask] += rate * ((points[j] - points[i]) @ integral) / 4
    assert intensities.min() >= -1.0e-14
    signs = np.array([1 - 2 * (i.bit_count() % 2) for i in range(1 << n)])
    idx = np.arange(1 << n)
    characters = signs[idx[:, None] & idx]
    laplace = 1 + (1 - characters) @ intensities
    coefficients = (signs == 1) / laplace
    prob = (characters @ coefficients) / (1 << n)
    assert prob.min() >= -1.0e-14 and abs(prob.sum() - 1) < 1.0e-14
    bits = np.arange(1 << n)[:, None] >> np.arange(n) & 1
    sep = (bits.T * prob) @ (1 - bits) * 2
    scaled = rate * cdist(points, points)
    assert np.allclose(sep, 0.5 * scaled / (1 + scaled), atol=1.0e-13, rtol=0)
    return prob


def density(ham, temp):
    eig, vec = eigh(ham)
    if temp:
        p = np.exp(-(eig - eig[0]) / temp)
    else:
        p = (eig == eig[0]).astype(float)
    return (vec * (p / p.sum())) @ vec.T


def replica(rng, quantum, temp):
    # The local Hamiltonian need not commute with the measured spins.
    points = np.array([[0, 0], [1, 0], [0, 1], [2, 1]])
    n = len(points)
    m = 1 << n
    idx = np.arange(m)
    spins = 1 - 2 * (idx[:, None] >> np.arange(n) & 1)
    x = [np.eye(m)[idx ^ (1 << i)] for i in range(n)]
    r = cdist(points, points)
    p = rng.uniform(2.01, 3)
    rate = 10 ** rng.uniform(-3, 1)
    j = np.power(r, -p, where=r > 0, out=np.zeros_like(r))
    long = np.diag(0.5 * np.einsum("ij,ij->i", spins @ j, spins))
    short = np.diag(spins @ rng.normal(size=n))
    for i, k in combinations(range(n), 2):
        short += rng.normal() * np.diag(spins[:, i] * spins[:, k])
        if quantum:
            short += rng.normal() * (x[i] @ x[k]) + rng.normal() * np.diag(spins[:, i]) @ x[k]
    f, g = np.sort(rng.normal(size=2))
    mag = np.diag(spins.sum(1))
    H = [short + long - t * mag for t in (f, g)]
    rho = [density(h, temp) for h in H]
    joint = np.kron(*rho)
    op = lambda h1, h2: np.kron(h1, np.eye(m)) + np.kron(np.eye(m), h2)
    observable = (op(*H), op(long, long), op(-f * mag, -g * mag))
    costs = np.zeros(3)
    for mask, weight in enumerate(masks(points, rate)):
        left, right = np.divmod(np.arange(m * m), m)
        exchange = mask & (left ^ right)
        perm = (left ^ exchange) * m + (right ^ exchange)
        diff = joint[np.ix_(perm, perm)] - joint
        delta = np.array([(o * diff).sum() for o in observable])
        assert delta[0] >= -1.0e-11
        costs += weight * delta
    D = (spins[:, None, :] - spins[None, :, :]).reshape(-1, n)
    W = j * (rate * r) / (1 + rate * r)
    predicted = -0.25 * (((D @ W) * D).sum(1) @ joint.diagonal())
    change = (rho[1].diagonal() - rho[0].diagonal()) @ spins.sum(1)
    assert change >= -1.0e-11
    assert np.isclose(costs[1], predicted, atol=1.0e-12, rtol=0)
    assert np.isclose(costs[2], 0.5 * (g - f) * change, atol=1.0e-12, rtol=0)
    return max(abs(costs[1] - predicted), abs(costs[2] - 0.5 * (g - f) * change))


def repair(rng):
    d = rng.integers(1, 7)
    s = d + rng.choice([1.0, rng.uniform(0.002, 1)])
    pts = np.unique(rng.integers(-6, 7, size=(90, d)), axis=0)
    r = cdist(pts, pts)
    t = 10.0 ** rng.uniform(-4, 0)
    w = np.power(r, 1 - s, where=r > 0, out=np.zeros_like(r)) / (1 + t * r)
    good = (1 + r) ** (1 - s) / (1 + t * r)
    assert np.linalg.eigvalsh(good)[0] >= -1.0e-10
    off = r > 0
    remainder = (w - good)[off] * (1 + t * r[off])
    assert np.all(remainder >= -1.0e-14)
    assert np.all(remainder <= (s - 1) * r[off] ** (-s) + 1.0e-14)
    return np.linalg.eigvalsh(w)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=118)
    parser.add_argument("--trials", type=int, default=24)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    errors = [replica(rng, i % 2, [0.0, 0.17, 1.2][(i // 2) % 3]) for i in range(args.trials)]
    eig = [repair(rng) for _ in range(5 * args.trials)]
    assert np.isfinite(min(eig)) and min(eig) < 0
    print(
        f"seed {args.seed}  replica masks {16*args.trials}  max error {max(errors):.3g}"
        f"  PSD tests {len(eig)}  most negative uncorrected eigenvalue {min(eig):.6g}"
    )


if __name__ == "__main__":
    main()
