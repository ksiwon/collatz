"""Check the level-19 Krasikov–Lagarias witness at gamma = 8626/9485.

Usage: python kl_check_exact.py path/to/c_19.npy
The file supplies dyadic witness candidates. Every LP inequality is decided
with integers. The coefficient bounds use Python's arbitrary-size integers.
"""
import argparse
from pathlib import Path

import numpy as np


LEVEL = 19
P, Q = 8626, 9485
WEIGHT_SCALE = 1 << 26
WITNESS_SCALE = 1 << 24
CHUNK = 1 << 19


def lower_weight(a, b):
    """Compute floor(WEIGHT_SCALE * (a/b)**(P/Q)) by integer comparison."""
    target = WEIGHT_SCALE**Q * a**P
    denominator = b**P
    lo, hi = 0, 2 * WEIGHT_SCALE
    if hi**Q * denominator <= target:
        raise ValueError("upper bound for weight is too small")
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**Q * denominator <= target:
            lo = mid
        else:
            hi = mid
    return lo


def check(path):
    c = np.load(path, mmap_mode="r", allow_pickle=False)
    classes = 3 ** (LEVEL - 1)
    if c.shape != (classes,) or c.dtype != np.float64:
        raise ValueError("expected a level-19 vector of binary64 values")

    base, lift2, lift8 = (lower_weight(a, b) for a, b in ((1, 4), (3, 4), (3, 2)))
    # Bound all signed products and sums before using NumPy int64 arithmetic.
    cap = 4096
    if cap * WITNESS_SCALE * max(WEIGHT_SCALE, base + lift2, base + lift8) >= 2**63:
        raise ArithmeticError("int64 bounds exceeded")
    for start in range(0, classes, CHUNK):
        block = c[start : start + CHUNK]
        if not np.all((1 <= block) & (block <= cap)):
            raise ValueError("invalid witness range")

    def value(residues):
        # Binary scaling is exact on [1, cap]. Truncation defines a new witness.
        return (c[(residues - 2) // 3] * WITNESS_SCALE).astype(np.int64)

    min_slack = None
    min_residue = None
    for start in range(0, classes, CHUNK):
        m = 3 * np.arange(start, min(start + CHUNK, classes), dtype=np.int64) + 2
        rhs = base * value(4 * m % (3 * classes))
        for residue, factor, offset, weight in ((2, 4, 2, lift2), (8, 2, 1, lift8)):
            selected = slice(((residue - 2) // 3 - start) % 3, None, 3)
            parent = ((factor * m[selected] - offset) // 3) % classes
            lifts = np.minimum(value(parent), value(parent + classes))
            rhs[selected] += weight * np.minimum(lifts, value(parent + 2 * classes))
        slack = rhs - WEIGHT_SCALE * value(m)
        index = int(slack.argmin())
        local_min = int(slack[index])
        if local_min < 0:
            raise ValueError(f"inequality failed at residue {m[index]}: {local_min}")
        if min_slack is None or local_min < min_slack:
            min_slack, min_residue = local_min, int(m[index])
    print(f"PASS k={LEVEL} rows={classes} gamma={P}/{Q} weights={base},{lift2},{lift8}")
    print(f"minimum integer slack={min_slack} at m={min_residue}, denominator={WITNESS_SCALE * WEIGHT_SCALE}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--fraction", nargs=2, type=int, default=[P, Q],
                        help="numerator and denominator (previous run: 2159 2374)")
    args = parser.parse_args()
    P, Q = args.fraction
    if not 0 < P <= Q:
        parser.error("require 0 < numerator <= denominator")
    check(args.certificate)
