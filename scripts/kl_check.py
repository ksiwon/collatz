"""Independent check of a saved K-L certificate c_k.npy at a given lambda.
Works directly with residues m mod 3^k (not the j-index used by the solver).
Checks (L0)-(L4) of L_k^NT(lambda): c>=1 and c_m <= c_{4m} lam^-2 + cbar_{..} lam^{shift}.
usage: python kl_check.py k lambda   (needs c_k.npy written by kl_solve.py in the same folder)"""
import sys, math, os
import numpy as np

k = int(sys.argv[1]); lam = float(sys.argv[2])
HERE = os.path.dirname(os.path.abspath(__file__))
c = np.load(os.path.join(HERE, f"c_{k}.npy"))
M = 3 ** k; M1 = 3 ** (k - 1)
assert c.size == M1
AL = math.log2(3.0)
CH = 1 << 22
def cm(m):            # value of c at residue m (m = 2 mod 3), m array mod 3^k
    return c[(m - 2) // 3]
worst = math.inf; cmin = math.inf; cmax = 0.0; cnt = [0, 0, 0]
for j0 in range(0, M1, CH):
    m = 3 * np.arange(j0, min(M1, j0 + CH), dtype=np.int64) + 2
    lhs = cm(m)
    cmin = min(cmin, lhs.min()); cmax = max(cmax, lhs.max())
    rhs = cm((4 * m) % M) * lam ** -2
    r9 = m % 9
    for res, num, sh in ((2, lambda x: (4 * x - 2) // 3, AL - 2), (8, lambda x: (2 * x - 1) // 3, AL - 1)):
        sel = r9 == res
        t = num(m[sel]) % M1                      # class mod 3^(k-1), must be 2 mod 3
        assert (t % 3 == 2).all()
        cb = np.minimum(np.minimum(cm(t), cm(t + M1)), cm(t + 2 * M1))
        rhs[sel] += cb * lam ** sh
        cnt[0 if res == 2 else 2] += int(sel.sum())
    cnt[1] += int((r9 == 5).sum())
    worst = min(worst, (rhs / lhs).min())
print(f"k={k} lambda={lam} gamma={math.log2(lam):.7f} classes(2,5,8 mod 9)={cnt} min c={cmin:.6f} max c={cmax:.4f} "
      f"min RHS/LHS={worst:.12f} -> {'FEASIBLE' if worst >= 1 + 1e-9 and cmin >= 1 else 'NOT feasible'}")
