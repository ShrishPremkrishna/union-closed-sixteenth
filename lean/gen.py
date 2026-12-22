"""Write Sixteenth/Data*.lean from ../checks/certificates. Not trusted: the kernel checks the output."""
import json
import sys
from fractions import Fraction as F
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "checks"))
from check import ESTIMATES, SCALE  # noqa: E402

NAMES = {"low": "Low", "main": "Main", "fourth": "Fourth"}


def rat(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator} / {x.denominator}"


def leaf(l, n, L):
    P = [0] * (n + 1)
    for j in range(n - 1, 0, -1):
        P[j] = P[j + 1 if j + 1 <= n else j] + l["t"][j - 1] * (L // (j * (j + 1)))
    rows = [f"⟨{m}, {P[m]}, {l['g'][m - 1]}, {l['h'][m - 1]}⟩" for m in range(1, n)] + [f"⟨{n}, 0, 0, 0⟩"]
    return (".leaf ⟨[" + ", ".join(rows) + f"],\n  {l['slope']}, {l['intercept']}⟩")


def tree(t, n, L):
    if "t" in t:
        return leaf(t, n, L)
    j, k = t["split"]
    return f".node {j - 1} {k}\n ({tree(t['below'], n, L)})\n ({tree(t['above'], n, L)})"


def interval(item, E):
    lo, hi = F(item["from"], 128), F(item["to"], 128)
    V = hi / (2 + hi)
    X = sorted({F(0), V} | {F(1, q * 2**k) for q in (3, 4) for k in range(E["D"] + 1) if F(1, q * 2**k) < V})
    pieces = []
    for x, y in zip(X, X[1:]):
        k = next((k for k in range(E["D"] + 1) if x >= F(1, 6 * 2**k)), None)
        if k is None or k == E["D"]:
            pieces.append((E["D"], "false"))
        elif x >= F(1, 4 * 2**k):
            pieces.append((k, "false"))
        else:
            pieces.append((k, "true"))
    L = lcm(*range(1, E["n"] + 1))
    ks = ", ".join(rat(x) for x in X)
    ps = ", ".join(f"⟨{k}, {c}⟩" for k, c in pieces)
    return f"⟨{rat(lo)}, {rat(hi)}, {rat(V)}, {L}, [{ks}],\n [{ps}],\n {tree(item['tree'], E['n'], L)}⟩"


for name, E in ESTIMATES.items():
    data = json.loads((HERE.parent / "checks/certificates" / f"{name}.json").read_text())
    ident = NAMES[name].lower()
    out = ["import Sixteenth.Check", "", f"/-! The certificate `{name}`, written by `gen.py`. -/", "",
           "namespace Sixteenth", "", f"def {ident}Params : Params := ⟨{rat(E['a'])}, {rat(E['c'])}, {rat(E['u'])}, {E['n']}, {E['J']}⟩", ""]
    for i, item in enumerate(data):
        out += [f"def {ident}{i} : Interval :=\n {interval(item, E)}", ""]
    out += [f"def {ident}Cert : List Interval := [" + ", ".join(f"{ident}{i}" for i in range(len(data))) + "]", ""]
    out += [f"theorem {ident}{i}_ok : {ident}{i}.ok {ident}Params = true := by decide +kernel" for i in range(len(data))]
    out += ["", f"theorem {ident}_cover : coverOk 0 {ident}Cert = true := by decide +kernel", ""]
    out += [f"theorem {ident}_ok : ∀ I ∈ {ident}Cert, I.ok {ident}Params = true := by", f"  simp only [{ident}Cert, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]",
            "  exact ⟨" + ", ".join(f"{ident}{i}_ok" for i in range(len(data))) + "⟩" if len(data) > 1 else f"  exact {ident}0_ok", "", "end Sixteenth", ""]
    (HERE / "Sixteenth" / f"Data{NAMES[name]}.lean").write_text("\n".join(out))
    print(name, len(data), "intervals")
