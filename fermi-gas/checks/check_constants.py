"""Disk spectra for comparison with the distinct slab calculation."""

from math import log
import numpy as np
from check_matrix import DISK, prediction, radial_eigenvalues
from check_slab import disk_prediction_from_slab

if __name__ == "__main__":
    np.set_printoptions(precision=10)
    for mixed in (False, True):
        print("\nSmooth mixed occupation" if mixed else "\nPure two-component projection")
        mean, bulk, jump, _ = prediction(mixed)
        reference = disk_prediction_from_slab(512, mixed, mean, bulk, jump, density=0.41, points=96)
        print("Reference from W=512", reference, flush=True)
        first_error = None
        for L in (8, 16, 32, 64, 128, 256):
            traces, n = radial_eigenvalues(DISK, L, mixed, method="eigen" if mixed else "closed")
            assert abs(n - mean * L**2) < 1.0e-6
            value = traces / L - L * bulk - log(L) * jump
            resid = value - reference
            print(f"L={L:4d}", value, "compared to slab", resid, flush=True)
            if first_error is None:
                first_error = abs(resid[1])
        assert abs(resid[1]) < first_error
    print("Both disk-to-slab approach checks passed.")
