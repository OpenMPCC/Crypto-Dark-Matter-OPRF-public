"""Model both attacks for a non-systematic code of length r' (n = 2r' + 2): related inputs per
branch (Shin et al., eq. 12) and the integral-attack cost criterion (r_min * cost_min vs 121)."""
from math import lgamma, log, log2, ceil
L3 = log2(3)
def lc(n, k):  # log2 binomial
    return (lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)) / log(2)

def cheapest_differential(d, rp):
    """GV estimate: smallest a + b*log2(3) such that some nonzero eps in F3^d of weight a has
    G*eps of weight b, for a random G in F3^{rp x d}: C(d,a) 2^a C(rp,b) 2^b >= 3^rp."""
    best = None
    for a in range(1, d + 1):
        for b in range(0, rp + 1):
            if lc(d, a) + a + lc(rp, b) + b >= rp * L3:
                c = a + b * L3
                if best is None or c < best[0]:
                    best = (c, a, b)
                break   # larger b only costs more for this a
    return best

d, t, budget = 128, 82, 121
print("check vs writeup Table 1 (C): non-systematic n'=191 -> (43, 30), cost 91")
print("  model:", cheapest_differential(d, 191))
print()
print(f"{'r_prime':>7} {'n':>4} | shift attack: log2 E[pairs]/branch | integral: (a,b) cost r_min r_min*cost verdict(>121 blocks)")
for rp in (128, 150, 160, 170, 176, 180, 191, 192, 200, 224):
    n = 2 * rp + 2
    shift = 2 * d - (rp + 2) * L3
    c, a, b = cheapest_differential(d, rp)
    rmin = ceil(log2(n / t))
    prod = rmin * c
    print(f"{rp:>7} {n:>4} | {shift:>8.1f} | ({a},{b}) {c:6.1f} {rmin:>3} {prod:7.1f} {'blocked' if prod > budget else 'AFFORDABLE'} x{prod/budget:.2f}")
