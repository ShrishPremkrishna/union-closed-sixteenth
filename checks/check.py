"""Exact checker for "Union-closed families of density at least one sixteenth".

    python3 -I check.py

Python 3.10 or later, standard library and rational arithmetic only. It has two parts.

  Part 1 checks the certificates for the three layer estimates (Proposition 9).
  Every number in a certificate is read from the file and tested against the
  inequality it has to satisfy. Nothing about how it was found is used.

  Part 2 checks the arithmetic of Sections 7 and 8, where the layers are added.

Equation and table numbers refer to paper/sixteenth.pdf. In the certificates
"slope" and "intercept" are sigma and tau of (16).
"""
import json
from fractions import Fraction as F
from pathlib import Path

SCALE = 10**8          # certificate entries are integers in units of 1/SCALE
LAMBDA_UNITS = 128     # interval endpoints for lambda are in units of 1/128

# Table 1: a b - s <= c + u v, cutoff n (a power of two), depth D, J tracked levels
ESTIMATES = {
    "low":    dict(a=F(1, 2), c=F(47, 2000), u=F(0), n=64, D=4, J=5),
    "main":   dict(a=F(3, 2), c=F(487, 10000), u=F(0), n=32, D=6, J=9),
    "fourth": dict(a=F(1231, 519), c=F(49, 2076), u=F(133, 346), n=8, D=4, J=3),
}


def require(condition, *what):
    if not condition:
        raise SystemExit(f"FAILED: {what}")


# ---------------------------------------------------------------- Part 1

def f(D, x):
    """The lower profile f_D of (4), for 0 <= x <= 1/3."""
    require(0 <= x <= F(1, 3), "profile argument", x)
    if x <= F(1, 3 * 2**D):
        return D * x
    k = next(k for k in range(D) if x >= F(1, 6 * 2**k))
    return k * x + max(F(0), F(1, 2**(k + 1)) - 2 * x)


def theta(m):
    """Largest average degree of an m-point subgraph of a cube, from (3)."""
    return F(2 * sum(i.bit_count() for i in range(m)), m)


def check_prices(n, t, g, h):
    """Conditions (5)-(7) for the finite sequences, extended by zero from n on.

    For m >= n they hold trivially, since then g_m = h_m = P_m = 0.
    """
    require(all(0 <= t[j] <= 1 for j in range(1, n)), "0 <= t <= 1")
    P = [F(0)] * (n + 1)
    for j in range(n - 1, 0, -1):
        P[j] = P[j + 1] + t[j] / (j * (j + 1))
    for m in range(1, n):
        require(g[m] >= 0 and 0 <= h[m] <= 1, "signs", m)
        if m > 1:
            require(h[m] * (m - 1) <= h[m - 1] * m, "h_m/m nonincreasing", m)
        for l in range(1, m):
            require(g[m] * (F(1, l) - F(1, m)) <= P[l] - P[m], "(6)", l, m)
            for eps in (0, 1):
                d = 1
                while (2**d + 1 - eps) * l <= m:
                    require(2 * d * h[m] <= m * (P[l] - P[m]) + eps * g[m], "(7)", l, m, d, eps)
                    d += 1
    return P


def least_on_interval(lo, hi, square, kappa, c):
    """Minimum of square x^2 + (c - kappa) x + 2c over lo <= x <= hi, for square >= 0."""
    require(square >= 0, "convexity")
    points = [lo, hi]
    if square > 0:
        points.append(min(max((kappa - c) / (2 * square), lo), hi))
    return min(square * x * x + (c - kappa) * x + 2 * c for x in points)


def check_leaf(E, lo, hi, X, Y, box, leaf):
    a, c, u, n, J = (E[k] for k in "acunJ")
    seq = {}
    for name, length in (("t", n - 1), ("g", n - 1), ("h", n - 1), ("slope", J), ("intercept", J)):
        require(len(leaf[name]) == length and all(type(z) is int for z in leaf[name]), "leaf shape", name)
        seq[name] = [F(0)] + [F(z, SCALE) for z in leaf[name]] + [F(0)]    # 1-based
    t, g, h, slope, intercept = (seq[k] for k in ("t", "g", "h", "slope", "intercept"))
    P = check_prices(n, t, g, h)

    # (16): affine minorants, tested at the breakpoints in the allowed range
    for j, (left, right) in enumerate(box, 1):
        for i in range(left, right + 1):
            require((1 - t[j]) * Y[i] / (j * (j + 1)) >= slope[j] * X[i] + intercept[j], "(16)", j, i)

    # (17): the quadratic is positive for m = 1, ..., n
    least = None
    for m in range(1, n + 1):
        P_m, h_m = (P[m], h[m]) if m < n else (F(0), F(0))
        kappa = (a - 2 + theta(m)) / m + 2 * P_m - sum(slope[m:J + 1]) - sum(intercept) - u
        q = least_on_interval(lo, hi, h_m * theta(m) / m, kappa, c)
        require(q > 0, "(17)", m, q)
        least = q if least is None else min(least, q)
    return least


def check_tree(E, lo, hi, X, Y, box, node):
    """A split covers its box, because R_1 <= R_2 <= ... ; return (leaves, least slack)."""
    if "split" not in node:
        return 1, check_leaf(E, lo, hi, X, Y, box, node)
    j, k = node["split"]                       # compare R_j with the breakpoint X[k]
    require(1 <= j <= E["J"] and box[j - 1][0] < k < box[j - 1][1], "split", j, k)
    below = [(l, min(r, k)) if i <= j else (l, r) for i, (l, r) in enumerate(box, 1)]
    above = [(max(l, k), r) if i >= j else (l, r) for i, (l, r) in enumerate(box, 1)]
    n1, s1 = check_tree(E, lo, hi, X, Y, below, node["below"])
    n2, s2 = check_tree(E, lo, hi, X, Y, above, node["above"])
    return n1 + n2, min(s1, s2)


def check_interval(E, item):
    """One interval for lambda with its tree; return (leaves, least slack)."""
    lo, hi = F(item["from"], LAMBDA_UNITS), F(item["to"], LAMBDA_UNITS)
    require(0 <= lo < hi <= 1, "lambda interval")
    V = hi / (2 + hi)                          # largest v on this interval
    X = sorted({F(0), F(1)} | {min(F(1), 1 / (q * 2**k * V)) for q in (3, 4) for k in range(E["D"] + 1)})
    Y = [f(E["D"], V * x) / V for x in X]
    return check_tree(E, lo, hi, X, Y, [(0, len(X) - 1)] * E["J"], item["tree"])


def check_estimate(name, intervals):
    E = ESTIMATES[name]
    n = E["n"]
    require(n & (n - 1) == 0 and E["J"] < n, "cutoff")
    require(theta(n) == n.bit_length() - 1 and E["a"] - 2 + theta(n) >= F(3, 2), "tail m >= n")
    require(intervals[0]["from"] == 0 and intervals[-1]["to"] == LAMBDA_UNITS
            and all(x["to"] == y["from"] for x, y in zip(intervals, intervals[1:])),
            "the lambda intervals cover [0, 1]")
    results = [check_interval(E, item) for item in intervals]
    return sum(r[0] for r in results), min(r[1] for r in results)


# ---------------------------------------------------------------- Part 2

ALPHA = {4: F(38, 1000), 5: F(55, 1000), 6: F(47, 1000), 7: F(34, 1000),
         8: F(22, 1000), 9: F(14, 1000), 10: F(8, 1000)}
TARGET = F(3, 32)      # 3/2 times 1/16


def K(i):
    return F(3 * (2**i - 2), 4)


def gamma(j, al):
    return 1 + sum(x for i, x in al.items() if i <= j)


def C(j, al):
    return j - F(7, 2) + sum(x * (j - i - 3) for i, x in al.items() if i <= j)


def Lam(j, al):
    return C(j, al) - al.get(j, 0) * K(j)


def Omega(w, al):
    return w + F(1, 2) + sum(x * (w - i + 1) for i, x in al.items())


def layer_caps():
    """Bounds for the first four layers, before the factors 2^-j."""
    main, low, fourth = (ESTIMATES[k] for k in ("main", "low", "fourth"))
    require(main["a"] == F(3, 2) and low["a"] == F(1, 2) and main["u"] == low["u"] == 0, "slopes")
    x = ALPHA[4]
    require(fourth["a"] * (1 + x) == F(5, 2) - x, "fourth slope")
    require(fourth["u"] * (1 + x) == x * K(4), "fourth v-coefficient")
    last = fourth["c"] * (1 + x) + x * K(4) / 3
    require(last == F(63, 400), "fourth cap")
    return [main["c"], low["c"], main["c"], last]


def later_layers(w, al):
    """Layers 5, ..., w in units of 2^-w, with the dyadic rounding of v_j."""
    total = F(0)
    for j in range(5, w + 1):
        require(C(j, al) >= gamma(j, al) and Lam(j, al) >= 0, "coefficients", w, j)
        total += Lam(j, al) * (2**(w - j) // 3) + al.get(j, 0) * K(j) * F(2**(w - j), 3)
    return total


def check_long():
    caps = layer_caps()
    early = sum(x / 2**j for j, x in enumerate(caps, 1))
    for j in range(5, 11):
        require(C(j, ALPHA) >= gamma(j, ALPHA) and Lam(j, ALPHA) >= 0, "coefficients", j)
    slope = gamma(10, ALPHA)                   # C_{j+1} - C_j = slope from j = 10 on
    require(C(11, ALPHA) - C(10, ALPHA) == slope and C(10, ALPHA) >= slope, "slope")
    tail = F(5, 96) - ALPHA[4] / 48 - F(4, 3) * sum(x / 2**i for i, x in ALPHA.items() if i >= 5)
    bound = F(2, 3) * (early + tail)
    require(early + tail < TARGET and bound == F(17983, 288000), "limit", bound)

    # The members disjoint from W are paid for by the rounding: exactly at w = 13 ...
    def spare(w, frac):
        return C(w + 2, ALPHA) / 3 + sum(Lam(j, ALPHA) * frac(w - j) for j in range(5, w + 1)) - Omega(w, ALPHA)
    at13 = spare(13, lambda k: F(2**k % 3, 3))
    require(at13 == F(10753, 6000), "w = 13", at13)
    # ... and for w >= 14 already with every fractional part replaced by 1/3
    at14 = spare(14, lambda k: F(1, 3))
    require(at14 > 0 and C(15, ALPHA) > 2 * slope, "w >= 14")
    print(f"w >= 13: density at most {bound} = {float(bound):.7f} < 1/16; "
          f"spare {at13} at w = 13, at least {at14} from w = 14 on")


def check_short():
    caps = layer_caps()
    early = sum(x / 2**j for j, x in enumerate(caps, 1))
    for w in range(7, 13):
        al = {i: x for i, x in ALPHA.items() if i <= (4 if w <= 8 else 5)}
        paired = early * 2**w + later_layers(w, al) + Omega(w, al) / 2
        require(paired < TARGET * 2**w, "paired", w)
        # no pairs: the first three layer deficits are half-integers
        single = sum(F((2 * x * 2**(w - j)) // 1, 2) for j, x in enumerate(caps[:3], 1))
        single += caps[3] * 2**(w - 4) + later_layers(w, al) + Omega(w, al)
        sizes = [r for r in range(2**(w - 4), 2**w + 1)
                if F(3 * r, 2) + (w - 1) * (r % 2) <= single]
        require(sizes == ([2**(w - 4)] if w <= 8 else []), "sizes", w, sizes)
        if w == 8:
            require(single - F(3 * 16, 2) < 2, "S_* = 0 at w = 8")
        print(f"w = {w}: with pairs {float(F(2, 3) * paired / 2**w):.6f} < 1/16; "
              f"without pairs 3|F|/2 - S_* <= {single}, sizes |F| left: {sizes}")
    require(7 + 6 + 5 + 4 + 3 * 3 > 7 * (8 // 2), "incidences at w = 7")
    require(8 + 7 * 6 + 7 * 3 > 8 * (16 // 2), "incidences at w = 8")


def main():
    folder = Path(__file__).resolve().parent / "certificates"
    for name in ESTIMATES:
        leaves, least = check_estimate(name, json.loads((folder / f"{name}.json").read_text()))
        print(f"{name}: {leaves} leaves, least value of (17) is at least {(least * 10**6).__floor__()}e-6")
    check_long()
    check_short()
    print("all checks passed")


if __name__ == "__main__":
    main()
