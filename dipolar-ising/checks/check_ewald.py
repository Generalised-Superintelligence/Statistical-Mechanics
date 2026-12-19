"""Independent p=3 periodic Ising falsification using Arb intervals.

Requires python-flint and NumPy >= 2.0. Run with assertions enabled.
"""

import argparse
from dataclasses import dataclass
from collections import defaultdict
from functools import lru_cache
from math import ceil, sqrt
from time import perf_counter

from flint import arb, ctx
import numpy as np


ctx.dps = 68
PI = arb.pi()
SQRT_PI = PI.sqrt()
FIXED_POINT_SCALE = 10**15
BATCH_SIZE = 1 << 16


@dataclass
class Comparison:
    coupling: arb
    run_width: int | None
    weights: list
    integer_weights: np.ndarray
    target_signature: np.ndarray
    shortlist_threshold: int
    expected_words: set
    expected_signatures: set
    minimizers: set
    shortlisted: int = 0


def shifted_gaussian_sum_bound(coefficient):
    # For |a| <= 1/2 the j=0 term is <=1 and (|j|-1/2)^2
    # increases by at least two from one |j|>=1 to the next.
    return 1 + 2 * (-coefficient / 4).exp() / (1 - (-2 * coefficient).exp())


def shifted_gaussian_tail_bound(coefficient, cutoff):
    start = arb(cutoff) + arb(1) / 2
    return 2 * (-coefficient * start**2).exp() / (1 - (-2 * coefficient * (cutoff + 1)).exp())


def reciprocal_and_real_cutoffs(coefficient_x, coefficient_y):
    coeffs = (coefficient_x, coefficient_y)
    cutoffs = tuple(ceil(sqrt(128 / float(c))) for c in coeffs)
    sum_bounds = [shifted_gaussian_sum_bound(c) for c in coeffs]
    tail_bounds = [
        shifted_gaussian_tail_bound(c, cutoff) for c, cutoff in zip(coeffs, cutoffs, strict=True)
    ]
    return cutoffs, tail_bounds[0] * sum_bounds[1] + sum_bounds[0] * tail_bounds[1]


@lru_cache(maxsize=None)
def ewald_rectangle(width, height):
    area = width * height
    eta = PI / area
    real_limits, real_tail = reciprocal_and_real_cutoffs(eta * width**2 / 2, eta * height**2 / 2)
    reciprocal_limits, reciprocal_tail = reciprocal_and_real_cutoffs(
        PI**2 / (width**2 * eta), PI**2 / (height**2 * eta)
    )
    reciprocal_multiplier = 2 * SQRT_PI / area
    reciprocal_frequencies = []
    nx, ny = reciprocal_limits
    for mx in range(-nx, nx + 1):
        for my in range(-ny, ny + 1):
            # q=|k|^2/4 with k=2*pi*(mx/width,my/height).
            q = (PI * arb(mx) / width) ** 2 + (PI * arb(my) / height) ** 2
            root_z = (q / eta).sqrt()
            # Integral from 0 to eta of t^{-1/2} exp(-q/t).
            factor = 2 * eta.sqrt() * (-q / eta).exp()
            factor -= 2 * SQRT_PI * q.sqrt() * root_z.erfc()
            reciprocal_frequencies.append((mx, my, reciprocal_multiplier * factor))

    pair_error = 2 * arb(2).sqrt() * real_tail
    pair_error += 2 * reciprocal_multiplier * eta.sqrt() * reciprocal_tail
    return eta, real_limits, reciprocal_frequencies, arb(0, pair_error.upper())


@lru_cache(maxsize=None)
def image_kernel(width, height, dx, dy):
    """Enclose sum of (dx+width*mx,dy+height*my)^(-3) in Euclidean norm."""
    assert 0 <= dx <= width // 2 and 0 <= dy <= height // 2
    assert dx != 0 or dy != 0  # Self-image energies cancel in differences.
    eta, (nx, ny), frequencies, tail = ewald_rectangle(width, height)
    answer = arb(0)
    for mx in range(-nx, nx + 1):
        for my in range(-ny, ny + 1):
            squared_distance = arb((dx + width * mx) ** 2 + (dy + height * my) ** 2)
            root_z = (eta * squared_distance).sqrt()
            normalized_gamma = (
                root_z.erfc() + 2 * root_z * (-eta * squared_distance).exp() / SQRT_PI
            )
            answer += normalized_gamma / (squared_distance * squared_distance.sqrt())
    for mx, my, reciprocal_factor in frequencies:
        phase_over_pi = 2 * (arb(mx * dx) / width + arb(my * dy) / height)
        answer += reciprocal_factor * phase_over_pi.cos_pi()
    return answer + tail


@lru_cache(maxsize=None)
def displacement_groups(width, height):
    groups = defaultdict(list)
    for dx in range(width):
        for dy in range(height):
            if dx == dy == 0:
                continue
            key = (min(dx, width - dx), min(dy, height - dy))
            if width == height:
                key = tuple(sorted(key))
            groups[key].append((dx, dy))
    return dict(groups)


def score_weights(width, height, coupling):
    weights = []
    for dx, dy in displacement_groups(width, height):
        # On a two-site circumference the + and - nearest-neighbor
        # displacements coincide. Both still enter the planar energy.
        exchange_copies = 0
        if dx + dy == 1:
            period = width if dx == 1 else height
            exchange_copies = 2 if period == 2 else 1
        weights.append(-image_kernel(width, height, dx, dy) + exchange_copies * coupling)
    return weights


def spin_word(width, height, run_width=None, rotate=False, phase=0):
    value = 0
    for y in range(height):
        for x in range(width):
            along, across = (y, x) if rotate else (x, y)
            spin = across + ((along + phase) // run_width if run_width else 0)
            value |= (spin % 2) << (x + y * width)
    return value


def candidates(width, height, run_width, alternating):
    words = set()
    for rotate, along, across in [(False, width, height), (True, height, width)]:
        if across % 2 or (run_width and along % (2 * run_width)):
            continue
        if rotate and alternating:
            continue
        for phase in range(2 * run_width if run_width else 1):
            value = spin_word(width, height, run_width, rotate, phase)
            if value % 2:
                value ^= (1 << (width * height)) - 1
            if alternating:
                value &= (1 << width) - 1
            words.add(value)
    assert words
    return words


def groups_of_mismatches(words, width, height, alternating):
    # In the alternating test words encode row zero and odd rows are its
    # complement. Otherwise the words encode the complete torus.
    number_of_bits = width if alternating else width * height
    full_mask = (1 << number_of_bits) - 1
    result = []
    for offsets in displacement_groups(width, height).values():
        counts = np.zeros(len(words), dtype=np.int64)
        for dx, dy in offsets:
            moved = words
            if dx:
                high_per_row = ((1 << dx) - 1) << (width - dx)
                high = sum(high_per_row << (width * y) for y in range(number_of_bits // width))
                moved = ((moved & (full_mask ^ high)) << dx) | ((moved & high) >> (width - dx))
            if dy and not alternating:
                shift = width * dy
                moved = ((moved << shift) & full_mask) | (moved >> (number_of_bits - shift))
            count = np.bitwise_count(words ^ moved)
            if alternating:
                if dy % 2:
                    count = width - count
                counts += height * count.astype(np.int64)
            else:
                counts += count
        result.append(counts)
    return np.array(result, dtype=np.int64)


def interval_dot(vector, weights):
    return sum(int(value) * weight for value, weight in zip(vector, weights, strict=True))


def trial_energies(width_limit):
    # Trial energies use the torus of height two and period 2h. They are
    # quoted relative to the all-+ state, which has one common energy
    # density on every torus.
    baselines = []
    slopes = []
    for h in range(1, width_limit + 2):
        width, height = 2 * h, 2
        words = np.array([spin_word(width, height, h)], dtype=np.uint64)
        mismatch = groups_of_mismatches(words, width, height, False)[:, 0]
        area = width * height
        baselines.append(interval_dot(mismatch, score_weights(width, height, arb(0))) / area)
        slopes.append(
            interval_dot(mismatch, score_weights(width, height, arb(1))) / area - baselines[-1]
        )
        assert slopes[-1].contains(2 + arb(2) / h)
    crossings = [
        (right_energy - left_energy) / (left_slope - right_slope)
        for left_energy, right_energy, left_slope, right_slope in zip(
            baselines[:-1], baselines[1:], slopes[:-1], slopes[1:], strict=True
        )
    ]
    for left, right in zip(crossings[:-1], crossings[1:], strict=True):
        assert left < right
    assert all(c.rad() < arb("1e-50") for c in crossings)
    return crossings


def verify_grid(width, height, comparisons, alternating=False):
    start = perf_counter()
    bits = width if alternating else width * height
    assert bits <= 63 and max(width, height) <= 40
    count = 1 << (bits - 1)  # Fix the spin at the origin by global reversal.
    multiplicities = [len(offsets) for offsets in displacement_groups(width, height).values()]
    records = []
    for coupling, run_width in comparisons:
        weights = score_weights(width, height, coupling)
        expected_words = candidates(width, height, run_width, alternating)
        expected_mismatches = groups_of_mismatches(
            np.array(sorted(expected_words), dtype=np.uint64), width, height, alternating
        ).T
        target = expected_mismatches[0]
        assert all(
            interval_dot(signature - target, weights).contains(0)
            for signature in expected_mismatches
        )
        expected_signatures = {tuple(signature) for signature in expected_mismatches}
        rounded_weights = np.array(
            [int((w * FIXED_POINT_SCALE + arb("0.5")).floor().unique_fmpz()) for w in weights],
            dtype=np.int64,
        )
        assert all(
            abs(w * FIXED_POINT_SCALE - int(r)) <= arb("0.5")
            for w, r in zip(weights, rounded_weights, strict=True)
        )
        # Check fixed-size arithmetic bounds before using int64. Rounding could
        # displace a pairwise score comparison by at most half the sum of the
        # respective multiplicities times the area. Use a factor of one.
        errors = width * height * sum(multiplicities)
        assert (
            width
            * height
            * sum(m * abs(int(w)) for m, w in zip(multiplicities, rounded_weights, strict=True))
            < 1 << 62
        )
        threshold = int(rounded_weights @ target) + errors
        records.append(
            Comparison(
                coupling,
                run_width,
                weights,
                rounded_weights,
                target,
                threshold,
                expected_words,
                expected_signatures,
                set(),
            )
        )

    for first in range(0, count, BATCH_SIZE):
        words = np.arange(first, min(first + BATCH_SIZE, count), dtype=np.uint64) << 1
        mismatch = groups_of_mismatches(words, width, height, alternating)
        for record in records:
            close = np.flatnonzero(record.integer_weights @ mismatch <= record.shortlist_threshold)
            record.shortlisted += len(close)
            for index in close:
                word = int(words[index])
                signature = mismatch[:, index]
                if tuple(signature) in record.expected_signatures:
                    record.minimizers.add(word)
                    continue
                gap = interval_dot(signature - record.target_signature, record.weights)
                assert gap > 0, (
                    f"Non-positive/undetermined interval {gap} on {width}x{height}, "
                    f"J={record.coupling}, trial width {record.run_width}, spin word 0x{word:x}"
                )

    for record in records:
        assert record.minimizers == record.expected_words, (
            width,
            height,
            record.coupling,
            record.run_width,
            record.expected_words ^ record.minimizers,
        )
        print(
            f"{width:2d}x{height}: J={record.coupling.str(39):>49} "
            f"h={str(record.run_width or 'stripe'):>6} {count:>10,} states "
            f"{len(record.minimizers):2d} minimizers {record.shortlisted:6,d} interval shortlist",
            flush=True,
        )
    print(f"Grid complete in {perf_counter() - start:.2f}s", flush=True)


def verify_mixed_columns(width, coupling, run_width):
    # At height two each column has a uniform mode X and a staggered
    # mode Y, with one equal to zero and the other in {-1,+1}.
    uniform = []
    staggered = []
    for displacement in range(width):
        dx = min(displacement, width - displacement)
        same_row = image_kernel(width, 2, dx, 0) if dx else arb(0)
        other_row = image_kernel(width, 2, dx, 1)
        if dx == 1:
            same_row -= coupling
        if dx == 0:
            other_row -= 2 * coupling
        uniform.append(same_row + other_row)
        staggered.append(same_row - other_row)

    uniform_minimum = sum((-1) ** d * a for d, a in enumerate(uniform))
    spectral_bounds = []
    for frequency in range(width // 2):
        cosines = [(arb(2 * frequency * d) / width).cos_pi() for d in range(width)]
        weighted = sum(a * c for a, c in zip(uniform, cosines, strict=True))
        spectral_bounds.append(((weighted - uniform_minimum) / (1 + cosines[1])).lower())
    spectral_bound = min(spectral_bounds)
    completion_cost = sum(abs(a) * min(d, width - d) for d, a in enumerate(staggered))
    assert spectral_bound > completion_cost
    assert spectral_bound > 0

    row = [(-1) ** (j // run_width) if run_width else 1 for j in range(width)]
    staggered_minimum = sum(
        a * sum(row[j] * row[(j + d) % width] for j in range(width)) / width
        for d, a in enumerate(staggered)
    )
    if run_width:
        assert uniform_minimum > staggered_minimum
    else:
        # Rotation of the infinite periodic stripe gives exact equality.
        assert (uniform_minimum - staggered_minimum).contains(0)
    return spectral_bound - completion_cost


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="skip the larger enumerations")
    args = parser.parse_args()

    largest_crossing = 11 if args.quick else 15
    crossings = trial_energies(largest_crossing)
    print("Independent Ewald crossings (p=3)", flush=True)
    for h, crossing in enumerate(crossings, 1):
        print(f"c{h:2d} {crossing.str(55)}", flush=True)

    published = [
        "0.4152030558751828190",
        "0.43941990286594504453",
        "0.44027907033310511597",
        "0.44031096003405425963",
        "0.44031218581380430686",
    ]
    for crossing, reference in zip(crossings[:5], published, strict=True):
        last_digit = len(reference.split(".")[1])
        assert abs(crossing - arb(reference)) < arb(10) ** -last_digit

    # For a fixed candidate, every competitor's gap is affine in J. Two
    # endpoint certificates therefore cover the entire intervening band.
    margin = arb("1e-34")

    def endpoints(h):
        lower = crossings[h - 2].upper() + margin if h > 1 else arb(0)
        upper = crossings[h - 1].lower() - margin
        return [(lower, h), (upper, h)]

    stripe = [(arb("0.44031223599068220183028553494483"), None), (arb("0.45"), None)]
    print("Complete spin enumeration, fixing reversal", flush=True)
    verify_grid(4, 4, endpoints(1) + endpoints(2) + stripe)
    verify_grid(8, 2, endpoints(4) + stripe)
    verify_grid(10, 2, endpoints(5) + stripe)
    if not args.quick:
        verify_grid(6, 4, endpoints(3) + stripe)
        verify_grid(12, 2, endpoints(6) + stripe)
    print("Profile enumeration and unrestricted 2-row sector certificate", flush=True)
    for h in range(7, 10 if args.quick else 13):
        width = 2 * h
        comparisons = endpoints(h) + stripe
        verify_grid(width, 2, comparisons, alternating=True)
        margins = [
            verify_mixed_columns(width, coupling, run_width) for coupling, run_width in comparisons
        ]
        minimum_margin = min(m.lower() for m in margins)
        certified_milliunits = int((1000 * minimum_margin).floor().unique_fmpz())
        print(
            f"{width}x2: all {1 << (2 * width - 1):,} reversal classes certified "
            f"on the two tested bands. Sector margin >= {certified_milliunits/1000:.3f}",
            flush=True,
        )


if __name__ == "__main__":
    main()
