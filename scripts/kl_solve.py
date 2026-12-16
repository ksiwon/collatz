"""Memory-lean K-L L_k^NT(lambda) solver with warm start from level k-1 (lifted solution).
usage: python kl_solve.py k_start k_end [lambda0]      (saves c_k.npy, appends to kl_solve.log)"""
import sys, time, math, os
import numpy as np

AL = math.log2(3.0)
CH = 1 << 23
HERE = os.path.dirname(os.path.abspath(__file__))

def F(c, lam, out):
    N = c.size; N3 = N // 3
    cbar = np.minimum(np.minimum(c[:N3], c[N3:2 * N3]), c[2 * N3:])
    a2, b0, b2 = lam ** -2, lam ** (AL - 2), lam ** (AL - 1)
    for j0 in range(0, N, CH):
        j = np.arange(j0, min(N, j0 + CH), dtype=np.int64)
        j *= 4; j += 2; j %= N
        np.take(c, j, out=out[j0:j0 + j.size])
    out *= a2
    o0 = out[0::3]; o2 = out[2::3]
    for u0 in range(0, N3, CH):
        u = np.arange(u0, min(N3, u0 + CH), dtype=np.int64)
        i0 = (4 * u) % N3
        o0[u0:u0 + u.size] += b0 * cbar[i0]
        i2 = (2 * u + 1) % N3
        o2[u0:u0 + u.size] += b2 * cbar[i2]
    return out

def ratio_minmax(Fc, c):
    lo, hi = math.inf, 0.0
    for j0 in range(0, c.size, CH):
        r = Fc[j0:j0 + CH] / c[j0:j0 + CH]
        lo = min(lo, r.min()); hi = max(hi, r.max())
    return lo, hi

def rho(c, Fc, lam, tol, maxit=100000):
    for it in range(maxit):
        F(c, lam, Fc)
        rmin, rmax = ratio_minmax(Fc, c)
        if rmax / rmin - 1 < tol:
            break
        np.multiply(c, Fc, out=c); np.sqrt(c, out=c)
        c /= c.min()
    return rmin, rmax, it

def log(msg):
    print(msg, flush=True)
    with open(os.path.join(HERE, "kl_solve.log"), "a") as f:
        f.write(msg + "\n")

def solve(k, lam0, tol=1e-7):
    t0 = time.time()
    N = 3 ** (k - 1)
    prev = os.path.join(HERE, f"c_{k-1}.npy")
    if os.path.exists(prev):
        c = np.tile(np.load(prev), 3)
    else:
        c = np.ones(N)
    Fc = np.empty(N)
    lam = lam0
    hist = []
    for step in range(40):
        rmin, rmax, it = rho(c, Fc, lam, tol)
        r = math.sqrt(rmin * rmax)
        hist.append((lam, r))
        log(f"  k={k} lam={lam:.9f} gamma={math.log2(lam):.7f} rmin={rmin:.9f} rmax={rmax:.9f} its={it} t={time.time()-t0:.0f}s")
        if abs(math.log(r)) < 3e-7: break
        if len(hist) >= 2:
            (l1, r1), (l2, r2) = hist[-2], hist[-1]
            lam = l2 - math.log(r2) * (l2 - l1) / (math.log(r2) - math.log(r1))
        else:
            lam = lam * r ** 0.5
    lams = lam
    lamc = lam
    while True:
        lamc -= 3e-6
        rmin, rmax, it = rho(c, Fc, lamc, tol)
        if rmin > 1 + 1e-7: break
    c /= c.min()
    np.save(os.path.join(HERE, f"c_{k}.npy"), c)
    log(f"k={k} N={N} lambda*~{lams:.7f} gamma*~{math.log2(lams):.7f} | cert: lambda={lamc:.7f} gamma={math.log2(lamc):.7f} "
        f"min F(c)/c={rmin:.9f} Cmax={c.max():.4f} cbar={c.mean():.4f} time={time.time()-t0:.0f}s")
    return lams

if __name__ == "__main__":
    k0, k1 = int(sys.argv[1]), int(sys.argv[2])
    lam = float(sys.argv[3]) if len(sys.argv) > 3 else 2 ** 0.8
    prevs = []
    for k in range(k0, k1 + 1):
        l = solve(k, lam)
        prevs.append(l)
        lam = l + (0.9 * (prevs[-1] - prevs[-2]) if len(prevs) >= 2 else 0.01)
