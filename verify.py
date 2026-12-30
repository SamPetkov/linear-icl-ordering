"""Exact point checks for Letey et al., ICLR 2026, Eqs. (16)-(22), (C.7)-(C.8).

Run with python -I -S -B verify.py. Uses only Python's standard library.
Choose the effective scale s first and back out the sample ratio tau.
This permits rational calculations without a numerical root solver.
"""
from fractions import Fraction as Q
from itertools import combinations


def mean(values):
    entries = list(values)
    return sum(entries, Q(0)) / len(entries)


def grid(d):
    return [Q(1, 2) + Q(2*i+1, 2*d) for i in range(d)]


def solve(xs, s, rho, alpha=Q(8), kappa=Q(1)):
    """Obtain K from implicit differentiation of the original equations."""
    assert mean(xs) == 1 and min(xs) >= 0
    delta = (1+rho) / alpha
    ys = [x/(x+s) for x in xs]
    h = mean(ys)
    A = 1-h/kappa
    sigma = s*A
    t = sigma-delta
    assert t > 0
    F = [1/(A*x+sigma) for x in xs]
    M = mean(F)
    assert A == 1-(1-sigma*M)/kappa
    tau = 1-t*M
    assert 0 < tau < 1

    # A'=(M+sigma M')/kappa and M'=-mean((1+x A')F(x)^2).
    G = mean(f*f for f in F)
    J = mean(x*f*f for x, f in zip(xs, F))
    Ap = (M-sigma*G)/(kappa+sigma*J)
    Fp = [-(1+x*Ap)*f*f for x, f in zip(xs, F)]
    Mp = mean(Fp)
    assert kappa*Ap == M+sigma*Mp
    N = rho+sigma-sigma**2*M-t*(1-2*sigma*M-sigma**2*Mp)
    D = tau-(1-2*t*M-t**2*Mp)
    assert N > 0 and D > 0
    q = N/D
    K = [q*f+(q*t-sigma**2)*fp for f, fp in zip(F, Fp)]
    scalar = rho+delta*(1+(q-2*sigma)*M+(q*t-sigma**2)*Mp)

    # Check the alternative scalar formulas after the original calculation.
    theta = mean(y*(1-y) for y in ys)
    b = (kappa-h)/(kappa-h+theta)
    v = t/sigma
    eps = 1-v
    R = (rho+delta*(2*h-1))/(delta*(1-h)+t*b*theta)
    assert R == v*q/sigma-1
    assert -sigma*sigma*Mp == 1-h-b*theta
    for y, k in zip(ys, K):
        assert v*k == (1-y)*(1+eps*R+v*b*R*y)
    for i, j in combinations(range(len(xs)), 2):
        if xs[i] != xs[j]:
            ratio = v*(K[j]-K[i])/(ys[j]-ys[i])
            assert ratio == R*(v*b*(1-ys[i]-ys[j])-eps)-1
    return tau, K, ys, v, scalar


def check_reversal(xs, kappa):
    tau, costs, ys, v, scalar = solve(xs, Q(32), Q(3), kappa=kappa)
    assert 0 < tau <= Q(1, 16)
    for i, j in combinations(range(len(xs)), 2):
        if xs[i] == xs[j]:
            assert costs[i] == costs[j]
            continue
        assert v*(costs[j]-costs[i])/(ys[j]-ys[i]) >= Q(7, 120)
    risk_plus = scalar+mean(x*k for x, k in zip(xs, costs))
    risk_minus = scalar+mean((2-x)*k for x, k in zip(xs, costs))
    variance = mean((x-1)**2 for x in xs)
    gap = risk_plus-risk_minus
    assert gap >= Q(343, 5888)*tau*variance
    return tau, gap


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert Q(5,3)*(Q(24,25)*Q(15,16)*Q(3,4)-Q(1,25))-1 == Q(7,120)
    assert 2*Q(7,120)*Q(15,23)*Q(49,64) == Q(343,5888)
    for d in [2, 4, 8, 16]:
        for kappa in [Q(1), Q(3,2), Q(10)]:
            check_reversal(grid(d), kappa)
    check_reversal([Q(0), Q(0), Q(2), Q(2)], Q(1))
    check_reversal([Q(1)]*4, Q(1))
    tau, gap = check_reversal(grid(4), Q(1))
    print("Finite-ratio check, d = 4, kappa = 1, s = 32")
    print("tau =", tau, "and risk gap =", gap)
    print("Rounded values", float(tau), float(gap))

    # Check a mixed ordering at the limiting critical noise with finite ratios.
    xs = grid(4)
    alpha, kappa, rho = Q(8), Q(1), Q(5,3)
    delta = Q(1,3)
    xstar = (mean(x*x for x in xs)+(1-delta)*(delta+1/(2*kappa)))/(1+delta)
    tau, K, _, _, _ = solve(xs, Q(10**6), rho, alpha, kappa)
    assert K[0] < K[1] and K[2] > K[3]
    for i, j in combinations(range(len(xs)), 2):
        slope = (K[j]-K[i])/(xs[j]-xs[i])
        coefficient = (2*xstar-xs[i]-xs[j])/(1+delta)**2
        assert abs(slope/tau**2 - coefficient) < Q(1,10000)
    print("At rho = 5/3, s = 10^6, d = 4, both pair signs occur")
    # Check the short-context theorem directly from the source formula.
    cases = 0
    for spectrum in [grid(4), [Q(0), Q(0), Q(0), Q(4)]]:
        for alpha in [Q(1,2), Q(2)]:
            for kappa in [Q(1,4), Q(1), Q(4)]:
                for rho in [Q(0), Q(1), Q(99)]:
                    for s in [Q(1), Q(3), Q(32), Q(1000)]:
                        h = mean(x/(x+s) for x in spectrum)
                        if s*(1-h/kappa) <= (1+rho)/alpha:
                            continue
                        tau, K, _, _, _ = solve(spectrum, s, rho, alpha, kappa)
                        for i, j in combinations(range(len(spectrum)), 2):
                            if spectrum[i] < spectrum[j]:
                                assert K[i] > K[j]
                        cases += 1
    print("Short-context ordering verified for", cases, "rational cases")
    print("All exact checks passed")


if __name__ == "__main__":
    main()


def fixed_ratio_examples():
    """Compare two spectra at the same sample ratio above the cutoff."""
    x = [Q(2, 9), Q(2, 3), Q(10, 9), Q(2)]
    y = [Q(1, 9)] + 3*[Q(35, 27)]
    for xs, scale, rho, gap in ((x, Q(2, 3), Q(2, 3), Q(41, 840)),
                                 (y, Q(7, 9), Q(26, 9), Q(96, 833))):
        tau, K, *_ = solve(xs, scale, rho, Q(80), Q(1))
        assert tau == Q(9, 16) > Q(39, 79)
        assert K[1]-K[0] == gap
        if xs == x:
            assert K[-1] < K[-2]
        else:
            assert len(set(K[1:])) == 1
        print("Fixed-ratio example", str(tau), "bottom gap", K[1]-K[0],
              "last gap", K[-1]-K[-2])

    tau, K, *_ = solve(x, Q(2), Q(285, 7), Q(80), Q(1))
    assert tau == Q(9,16)
    assert K[1]-K[0] == -Q(1469046897201,1149047613700)
    print("Fixed-ratio right endpoint at 285/7, bottom gap", K[1]-K[0])


fixed_ratio_examples()
