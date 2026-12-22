"""Finite tests of the lemmas against their definitions. Not part of the proof.

    python3 -I tests.py            all parts, about ten seconds
    python3 -I tests.py layers     one part: profile, transfer, layers,
                                   classification or rejection

Sets are bit masks and a family is a sorted tuple of masks. Everything here is
computed from the definitions in the paper, by brute force and in exact arithmetic.
"""
import copy
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check  # noqa: E402

rng = Random(16)


def union_closed(n):
    """All nonempty union-closed families on n <= 4 points."""
    N = 1 << n
    for code in range(1, 1 << N):
        fam = [x for x in range(N) if code >> x & 1]
        if all(code >> (x | y) & 1 for x in fam for y in fam):
            yield tuple(fam)


def closure(gens):
    fam = {0}
    for g in gens:
        fam |= {g | x for x in fam}
    return tuple(sorted(fam))


def drop(x, j):
    return (x & ((1 << j) - 1)) | (x >> (j + 1) << j)


def score(fam, n):
    return sum(2 * x.bit_count() - n for x in fam)


def boundary(W, n):
    W = set(W)
    return sum((x ^ (1 << i)) not in W for x in W for i in range(n))


def up(fam, n):
    return [y for y in range(1 << n) if any(x & ~y == 0 for x in fam)]


def link(fam, n, j):
    """Upward link of j, as a set of masks on the other n - 1 points."""
    rows = [drop(x, j) for x in fam if x >> j & 1]
    return set(up(rows, n - 1))


@lru_cache(None)
def downsets(n):
    if n == 0:
        return [frozenset(), frozenset({0})]
    small = downsets(n - 1)
    return [a | {x | 1 << (n - 1) for x in b} for a in small for b in small if b <= a]


@lru_cache(None)
def ratios(n):
    return sorted(((F(boundary(W, n), len(W)), W) for W in downsets(n) if W), key=lambda z: z[0])


def link_constant(H, n):
    """The largest admissible link constant, or None if there is no constraint."""
    best = None
    for j in range(n):
        gamma = link(H, n, j)
        for r, W in ratios(n - 1):
            if best is not None and r >= best:
                break
            if not W & gamma:
                best = r
                break
    return best


def fibres(B, n):
    core = {}
    for y in up(B, n):
        c = 0
        for x in B:
            if x & ~y == 0:
                c |= x
        assert c in B
        core[y] = c
    M = {x: 0 for x in B}
    e = {x: 0 for x in B}
    for y, x in core.items():
        M[x] += 1
        e[x] += (y & ~x).bit_count()
    return core, M, e


def random_prices(n0, kind):
    """Random t, then the largest g and h allowed by (5)-(7)."""
    t = [F(0)] + [F(1) if kind == 0 else F(rng.randint(0, 6), 6) for _ in range(1, n0)] + [F(0)]
    P = [F(0)] * (n0 + 1)
    for j in range(n0 - 1, 0, -1):
        P[j] = P[j + 1] + t[j] / (j * (j + 1))
    g, h = [F(0)] * (n0 + 1), [F(0)] * (n0 + 1)
    h[1] = F(1)
    for m in range(2, n0):
        g[m] = min((P[l] - P[m]) / (F(1, l) - F(1, m)) for l in range(1, m))
        h[m] = min([F(1), h[m - 1] * m / (m - 1)]
                   + [(m * (P[l] - P[m]) + eps * g[m]) / (2 * d)
                      for l in range(1, m) for eps in (0, 1) for d in range(1, 6)
                      if (2**d + 1 - eps) * l <= m])
    check.check_prices(n0, t, g, h)
    return t, h


def test_profile():
    n = 4
    best = {}
    for code in range(1 << (1 << n)):
        W = [x for x in range(1 << n) if code >> x & 1]
        b = sum(not code >> (x ^ (1 << i)) & 1 for x in W for i in range(n))
        inner = (n * len(W) - b) // 2
        lo, hi = best.get(len(W), (b, inner))
        best[len(W)] = (min(lo, b), max(hi, inner))

    @lru_cache(None)
    def Q(x):
        if x in (0, 1):
            return F(0)
        return Q(1 - x) if x > F(1, 2) else x + Q(2 * x) / 2
    for m, (lo, hi) in best.items():
        assert Q(F(m, 16)) == F(lo, 16)
        assert m == 0 or check.theta(m) == F(2 * hi, m)
    N = 1 << 12
    for x in range(N // 3 + 1):
        for D in (4, 6):
            assert Q(F(x, N)) >= 2 * F(x, N) + check.f(D, F(x, N))
    print("profile (2)-(4): all subsets of the 4-cube, all multiples of 1/4096 up to 1/3")


def test_transfer(families, prices, n0):
    count = equal = layers = 0
    closest = {k: None for k in check.ESTIMATES}
    for B, n in families:
        N = 1 << n
        core, M, e = fibres(B, n)
        size = {y: M[x] for y, x in core.items()}
        beta = {j: F(boundary([y for y in size if size[y] <= j], n), N) for j in range(1, N + 1)}
        eta = {}
        for x in B:
            eta[M[x]] = eta.get(M[x], F(0)) + F(2 * e[x], M[x] * N)
        # (11), where beta_j is constant for j >= N
        total = sum(beta[j] / (j * (j + 1)) for j in range(1, N)) + beta[N] / N
        assert F(score(B, n), N) == total - sum(eta.values())
        H = [y for y in range(N) if all((x | y) in B for x in B)]
        lam = link_constant(H, n)
        if lam is not None:
            for t, h in prices:
                left = lam * sum(h[min(m, n0)] * z for m, z in eta.items())
                right = sum(t[j] * beta[min(j, N)] / (j * (j + 1)) for j in range(1, n0))
                assert left <= right, ("transfer", B)
                count += 1
                equal += 0 < left == right
        b, v, s = F(len(B), N), F(len(core), N), F(score(B, n), N)
        if 3 * v < 1 and all(F(2 * len(link(H, n, j)), N) >= v for j in range(n)):
            layers += 1
            assert b <= v and s >= 3 * b - v
            for name, E in check.ESTIMATES.items():
                gap = E["c"] + E["u"] * v - (E["a"] * b - s)
                assert gap >= 0, (name, B)
                closest[name] = gap if closest[name] is None else min(closest[name], gap)
    print(f"transfer (8) and identity (11): {len(families)} families, {count} tests, equality {equal} times")
    print(f"estimates (12), (13): {layers} admissible families, least gaps",
          ", ".join(f"{k} {float(x):.4f}" for k, x in closest.items()))


def test_layers(rounds):
    """(18), (19) with p = 0 for any family containing the empty set, and the
    inequality in the proof of Lemma 14 that does not use the frequencies."""
    tested = 0
    for _ in range(rounds):
        n = rng.randint(4, 8)
        fam = closure([rng.randrange(1 << n) | 1 << rng.randrange(n) for _ in range(rng.randint(2, 7))])
        order, left, v, B = [], list(range(n)), [], []
        for _ in range(n):                         # minimum link with earlier points absent
            gone = sum(1 << q for q in order)
            rows = [x for x in fam if not x & gone]
            sizes = {}
            for q in left:
                rest = [i for i in left if i != q]
                gens = [x for x in rows if x >> q & 1]
                sizes[q] = sum(any(all(y >> k & 1 or not x >> i & 1 for k, i in enumerate(rest)) for x in gens)
                               for y in range(1 << len(rest)))
            q = min(left, key=lambda z: sizes[z])
            B.append([x for x in rows if x >> q & 1])
            left.remove(q)
            v.append(F(sizes[q], 1 << len(left)))
            order.append(q)
        after = [sum(1 << q for q in order[j:]) for j in range(n + 1)]
        w = n
        s = [sum(2 * (x & after[j + 1]).bit_count() - (w - j - 1) for x in B[j]) for j in range(w)]
        direct = F(3 * len(fam), 2) - sum(2 * (x & after[1]).bit_count() - (w - 1) for x in fam)
        slopes = [F(3, 2)] + [F(2 * j - 3, 2) for j in range(2, w + 1)]
        assert direct == w + F(1, 2) + sum(slopes[j] * len(B[j]) - s[j] for j in range(w))
        for i in range(1, w + 1):
            zero = [x for x in fam if not x & ~after[i - 1]]
            T = sum(2 * x.bit_count() - (w - i + 1) for x in zero)
            assert T == -(w - i + 1) + sum((i - j) * len(B[j]) + s[j] for j in range(i - 1, w))
            if i >= 2 and all(3 * z < 1 for z in v[:i]):
                others = sum(2 * (x & after[i - 1]).bit_count() - (w - i + 1) for x in fam if x & ~after[i - 1])
                assert -others <= 2**(w - i) * check.K(i) * (F(1, 3) - v[i - 1])
                tested += 1
    print(f"layer sums (18), (19): {rounds} random families; bound behind Lemma 14: {tested} cuts")


def is_block_family(fam, n):
    columns = {tuple(x >> i & 1 for x in fam) for i in range(n)}
    return len(fam) == 2**sum(any(c) for c in columns)


def test_classification():
    counts = []
    for n in range(1, 5):
        capped = [B for B in union_closed(n) if all(2 * sum(x >> i & 1 for x in B) <= len(B) for i in range(n))]
        assert all(is_block_family(B, n) for B in capped)
        counts.append(len(capped))
    print("families on 1, 2, 3, 4 points with all frequencies at most half:", counts, "- all are block families")


def leaves(node):
    return [node] if "t" in node else leaves(node["below"]) + leaves(node["above"])


def test_rejection():
    """Damage the certificates and check that the checker notices."""
    def rejected(test, *args):
        try:
            test(*args)
        except SystemExit:
            return True
        return False
    tried = 0
    for name, E in check.ESTIMATES.items():
        data = json.loads((HERE / "certificates" / f"{name}.json").read_text())
        weaker = dict(E, c=E["c"] * F(97, 100))
        assert any(rejected(check.check_interval, weaker, item) for item in data)
        tried += 1
        for k, item in enumerate(data):
            assert not rejected(check.check_interval, E, item)
            assert rejected(check.check_estimate, name, data[:k] + data[k + 1:])
            tried += 1
            for edit in ("t", "h", "g", "intercept", "slope", "prune"):
                bad = copy.deepcopy(item)
                leaf = rng.choice(leaves(bad["tree"]))
                if edit == "t":
                    leaf["t"][0] = check.SCALE + 1
                elif edit == "h":
                    leaf["h"][1] += check.SCALE // 2 + leaf["h"][1]
                elif edit == "g":
                    leaf["g"][1] += check.SCALE + 1
                elif edit in ("intercept", "slope"):
                    leaf[edit][0] += check.SCALE
                elif "split" in bad["tree"]:
                    bad["tree"] = bad["tree"]["below"]
                else:
                    continue
                assert rejected(check.check_interval, E, bad), (name, k, edit)
                tried += 1
    print(f"altered certificates: all {tried} rejected")


def transfer_part():
    small = [(B, n) for n in (1, 2, 3, 4) for B in union_closed(n)]
    for _ in range(400):
        B = closure([rng.randrange(1, 32) for _ in range(rng.randint(1, 6))])
        small.append((B if rng.random() < .3 else tuple(x for x in B if x), 5))
    n0 = 20
    test_transfer(small, [random_prices(n0, k) for k in range(5)], n0)


PARTS = {
    "profile": test_profile,
    "transfer": transfer_part,
    "layers": lambda: test_layers(400),
    "classification": test_classification,
    "rejection": test_rejection,
}

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    for part in sys.argv[1:] or PARTS:
        PARTS[part]()
        print(f"{part}: passed")
