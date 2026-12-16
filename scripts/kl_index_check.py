"""Independent zero-based index check of the k=19 Krasikov--Lagarias LP."""
import argparse
import math
import numpy as np

N = 3**18
L = N // 3
D = 1 << 24
W = 1 << 26


def weight(a, b, p, q):
    # Floating point gives a guess only. Prove both endpoints exactly.
    w = math.floor(W * (a / b)**(p / q))
    if not w**q * b**p <= W**q * a**p < (w+1)**q * b**p:
        raise ArithmeticError("coefficient enclosure failed")
    return w


def verify(path, p, q):
    if not 0 < p <= q:
        raise ValueError("require 0 < numerator <= denominator")
    data = np.load(path, mmap_mode="r", allow_pickle=False)
    if data.dtype != np.float64 or data.shape != (N,):
        raise ValueError("expected 3^18 binary64 values")
    a, b, c = (weight(x, y, p, q) for x, y in [(1, 4), (3, 4), (3, 2)])
    if 4096 * D * max(W, a + max(b, c)) >= 2**63:
        raise ArithmeticError("unsafe product")
    v = np.empty(N, dtype=np.int64)
    for i in range(0, N, 1 << 20):
        t = data[i:i+(1 << 20)]
        if not np.all((1 <= t) & (t <= 4096)):
            raise ValueError("bad candidate")
        v[i:i+len(t)] = t * D
    lower = v.reshape(3, L).min(axis=0)
    print(f"p/q={p}/{q}, D={D}, W={W}, weights={a,b,c}", flush=True)
    worst = []
    for r in range(3):
        # i = 3j+r represents m = 3i+2. The three lifts are L apart.
        minimum = (2**63, None)
        for start in range(0, L, 1 << 18):
            j = np.arange(start, min(start+(1 << 18), L), dtype=np.int64)
            i = 3*j+r
            gap = a*v[(4*i+2) % N] - W*v[i]
            if r == 0:
                gap += b*lower[4*j % L]
            if r == 2:
                gap += c*lower[(2*j+1) % L]
            u = gap.argmin()
            minimum = min(minimum, (int(gap[u]), int(3*i[u]+2)))
        worst.append(minimum)
        print(f"m = {3*r+2} mod 9: (slack, m) = {minimum}", flush=True)
    if min(worst)[0] < 0:
        raise ArithmeticError("infeasible rounded vector")
    print(f"PASS rows={N}, denominator={D*W}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vector")
    parser.add_argument("--fraction", nargs=2, type=int, default=[8626, 9485])
    args = parser.parse_args()
    verify(args.vector, *args.fraction)
