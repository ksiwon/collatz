"""Sample the block-length threshold over finite prefixes of 300 anchor orbits.

H1: the anchor orbit is below the affine threshold cofinally, i.e.
    E_N / N < log(81/49)/log(81/35)  (equivalently  mean block length < 1.599)
for infinitely many N, where E_N = sum_{n<N} (V_n - 1).

Anchor block (lean-collatz, M2d): y = 1 (mod 4), R = v2(3y+1) >= 2,
wz = (3y+1)/2^R + 1, V = v2(wz), next anchor y' = wz*(3/2)^(V-1) - 1.

Output (seed 1): mean V = 1.9988, mean R = 3.0020, 0/300 orbits below threshold at
N = 600, mean log2 growth per block = -0.83 (typical orbits contract through R,
which the worst-case R = 2 envelope discards)."""
import random, math

def v2(n):
    return (n & -n).bit_length() - 1

random.seed(1)
thr = math.log(81 / 49) / math.log(81 / 35)
tot = below_final = ever_after = sumV = sumR = cnt = 0
for t in range(300):
    y = random.getrandbits(4000) * 4 + 1
    E = N = hit = 0
    for n in range(600):
        R = v2(3 * y + 1)
        wz = (3 * y + 1) // 2 ** R + 1
        V = v2(wz)
        y = wz * 3 ** (V - 1) // 2 ** (V - 1) - 1
        assert y % 4 == 1
        E += V - 1; N += 1; sumV += V; sumR += R; cnt += 1
        if N >= 100 and E / N < thr:
            hit += 1
    tot += 1
    below_final += (E / N < thr)
    ever_after += (hit > 0)
print("threshold: mean V <", 1 + thr)
print("mean V", sumV / cnt, " mean R", sumR / cnt)
print("orbits below threshold at N=600:", below_final, "/", tot,
      "; at some N in [100,600]:", ever_after)
print("mean log2 growth per block  V*log2(3) - (R+V-1) =",
      (sumV * math.log2(3) - (sumR + sumV - cnt)) / cnt)
