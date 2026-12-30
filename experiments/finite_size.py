"""Finite-size stress test for linear attention. Run python finite_size.py."""
from pathlib import Path
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import csv
import numpy as np
from scipy.linalg import solve
from scipy.optimize import brentq
from scipy.stats import t as student

BASE = Path(__file__).resolve().parent
SEED = 30122026
DIMENSIONS = (16, 32, 64, 96, 128)
REPETITIONS = (2048, 1024, 512, 256, 128)


def prediction(x, rho, alpha=8, kappa=1, tau=1/16):
    # Solve the fixed point at the actual finite spectrum.
    delta = (1 + rho) / alpha
    def fixed(s):
        h = np.mean(x / (x + s))
        A = 1 - h / kappa
        return (s*A - delta)*(1-h) - (1-tau)*s*A
    s = brentq(fixed, 1.e-4, 1.e5, xtol=1.e-13)
    h = np.mean(x / (x+s))
    A = 1 - h/kappa
    sigma = s*A
    t = sigma-delta
    assert min(A, t) > 0
    F = 1 / (A*x + sigma)
    M = F.mean()
    assert abs(t*M - (1-tau)) < 1.e-10
    # Differentiate the implicit equations directly.
    Ap = (M - sigma*np.mean(F**2)) / (kappa + sigma*np.mean(x*F**2))
    Fp = -(1 + x*Ap)*F**2
    Mp = Fp.mean()
    q = (rho+sigma-sigma**2*M-t*(1-2*sigma*M-sigma**2*Mp))/(tau-(1-2*t*M-t*t*Mp))
    K = q*F + (q*t-sigma*sigma)*Fp
    return (2*(x-1)*K).mean()


def train(rng, x, rho, literal=False):
    d = len(x)
    n, ell = d*d//16, 8*d
    pool = rng.normal(size=(d, d))*np.sqrt(x)
    w = pool[rng.integers(0, d, size=n)]
    q = rng.normal(size=(n, d))/np.sqrt(d)
    responses = (q*w).sum(axis=1) + np.sqrt(rho)*rng.normal(size=n)
    if literal:
        U = rng.normal(size=(n, ell, d))/np.sqrt(d)
        y = (U @ w[:, :, None]).squeeze(-1) + np.sqrt(rho)*rng.normal(size=(n, ell))
        X = (y[:, None, :] @ U).squeeze(1)*(d/ell)
        variance = (y*y).mean(axis=1)
    else:
        # Draw sufficient statistics by conditioning the inputs on the labels.
        s = (w*w).sum(axis=1)/d + rho
        a = rng.chisquare(ell, size=n)/ell
        Z = rng.normal(size=(n, d))
        Z -= w*((w*Z).sum(axis=1)/(d*s*(1+np.sqrt(rho/s))))[:, None]
        X = w*a[:, None] + np.sqrt(d*s*a/ell)[:, None]*Z
        variance = s*a
    H = np.column_stack((X, variance))
    gram = (q @ q.T)*(H @ H.T)
    v = solve(gram, responses, assume_a="pos", check_finite=True)
    model = q.T @ (v[:, None]*H)
    if literal:
        design = (q[:, :, None]*H[:, None, :]).reshape(n, -1)
        direct = np.linalg.lstsq(design, responses, rcond=None)[0]
        np.testing.assert_allclose(model.ravel(), direct, atol=1e-10, rtol=2e-10)
    fitted = ((q @ model)*H).sum(axis=1)
    np.testing.assert_allclose(fitted, responses, atol=1.e-8, rtol=1.e-8)
    G = model[:, :-1]
    # The reflected and original test covariances have the same eigenvalues.
    return np.mean(2*(x-1)*((1+1/ell)*np.sum(G*G, axis=0)-2*np.diag(G)))


def main():
    summary = []
    with (BASE/"replicates.csv").open("w", newline="") as out:
        wr = csv.writer(out, lineterminator="\n")
        wr.writerow(("sampler", "d", "rho", "replicate", "conditional_risk_gap"))
        for mode, rho in (("conditional", 3), ("conditional", 0), ("literal", 3), ("literal", 0)):
            for d, count in zip(DIMENSIONS, REPETITIONS):
                if mode == "literal":
                    if d > 16:
                        continue
                    count = 512
                x = .5+(np.arange(d)+.5)/d
                rng = np.random.default_rng([SEED, d, rho, int(mode == "literal")])
                val = np.array([train(rng, x, rho, mode == "literal") for _ in range(count)])
                wr.writerows((mode,d,rho,i,y) for i,y in enumerate(val))
                out.flush()
                pred = prediction(x, rho)
                mean = val.mean()
                se = val.std(ddof=1)/np.sqrt(count)
                dy = student.ppf(.975, count-1)*se
                row = (mode,d,rho,count,pred,mean,se,mean-dy,mean+dy,(val>0).mean())
                summary.append(row)
                print(mode,d,rho,count,*(round(float(x),7) for x in row[4:]),flush=True)
    with (BASE/"summary.csv").open("w", newline="") as out:
        wr = csv.writer(out, lineterminator="\n")
        wr.writerow(("sampler","d","rho","count","prediction","mean","standard_error",
                     "low_95","high_95","fraction_positive"))
        wr.writerows(summary)


if __name__ == "__main__":
    main()
