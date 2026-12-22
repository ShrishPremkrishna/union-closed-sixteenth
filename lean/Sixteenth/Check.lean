import Mathlib
import Sixteenth.Iso

/-!
# The certificate checker

A certificate is the data of `checks/certificates/*.json`, with `P` in place of `t`. This file
defines the test `Interval.ok`, which the kernel evaluates. `Sound.lean` proves what it implies.

Positions on the profile are given as `z = V R_j`, where `V` is the largest possible `v` on the
interval for `lambda`. In this variable the breakpoints are `1 / (3 * 2^k)`, `1 / (4 * 2^k)`.
-/

namespace Sixteenth

/-- One row of Table 1. -/
structure Params where
  a : ℚ
  c : ℚ
  u : ℚ
  n : ℕ
  J : ℕ

/-- Common unit of `g`, `h`, slopes and intercepts. -/
def unit : ℤ := 100000000

/-- Entry `m` holds `P_m` in units of `1 / (unit * lcm)`, and `g_m`, `h_m` in units of `1 / unit`. -/
structure Entry where
  m : ℕ
  P : ℤ
  g : ℤ
  h : ℤ

structure Leaf where
  entries : List Entry
  slope : List ℤ
  intercept : List ℤ

/-- `node j k below above` compares `R_(j+1)` with breakpoint `k`. -/
inductive Tree
  | leaf (l : Leaf)
  | node (j k : ℕ) (below above : Tree)

/-- On the piece number `i` between two breakpoints the profile is bounded below by a line:
`k z` if `corner = false`, and `(k - 2) z + 1 / 2^(k+1)` if `corner = true`. -/
structure Piece where
  k : ℕ
  corner : Bool

structure Interval where
  lo : ℚ
  hi : ℚ
  V : ℚ
  /-- A common multiple of the numbers `j (j + 1)`. -/
  lcm : ℤ
  knots : List ℚ
  pieces : List Piece
  tree : Tree

def Piece.line (p : Piece) (z : ℚ) : ℚ :=
  if p.corner then ((p.k : ℚ) - 2) * z + 1 / 2 ^ (p.k + 1) else p.k * z

/-- The piece lies where its line is a valid lower bound. -/
def Piece.ok (p : Piece) (x y : ℚ) : Bool :=
  decide (3 * 2 ^ p.k * y ≤ 1) && (!p.corner || decide (1 ≤ 6 * 2 ^ p.k * x))

/-! ## The price conditions -/

/-- Conditions (5), (6), (7) for a pair `l < m`, cleared of denominators. In (7), `d ≤ 6` is
enough as `m < 128`. -/
def pairOk (L : ℤ) (x y : Entry) : Bool :=
  decide (y.g * L * ((y.m : ℤ) - x.m) ≤ x.m * y.m * (x.P - y.P)) &&
  ((!Nat.ble (2 * x.m) y.m) ||
    [1, 2, 3, 4, 5, 6].all fun (d : ℕ) => [0, 1].all fun (e : ℕ) =>
      (!Nat.ble ((2 ^ d + 1 - e) * x.m) y.m) ||
        decide (2 * (d : ℤ) * y.h * L ≤ y.m * (x.P - y.P) + (e : ℤ) * y.g * L))

def pairsOk (L : ℤ) : List Entry → Bool
  | [] => true
  | x :: l => l.all (pairOk L x) && pairsOk L l

/-- Consecutive entries: `0 ≤ t_m ≤ 1` and `h_m / m` nonincreasing. -/
def stepOk (L : ℤ) (x y : Entry) : Bool :=
  decide (y.P ≤ x.P) && decide ((x.m : ℤ) * (x.m + 1) * (x.P - y.P) ≤ unit * L) &&
    decide (y.h * x.m ≤ x.h * y.m)

def stepsOk (L : ℤ) : List Entry → Bool
  | x :: y :: l => stepOk L x y && stepsOk L (y :: l)
  | _ => true

def entryOk (x : Entry) : Bool := decide (0 ≤ x.g) && decide (0 ≤ x.h) && decide (x.h ≤ unit)

/-- The entries are `1, ..., n`, and everything vanishes at `n`. -/
def Leaf.pricesOk (l : Leaf) (L : ℤ) (n : ℕ) : Bool :=
  decide (l.entries.map Entry.m = List.range' 1 n) && l.entries.all entryOk &&
    pairsOk L l.entries && stepsOk L l.entries &&
    (l.entries.getLast?.all fun x => decide (x.P = 0) && decide (x.g = 0) && decide (x.h = 0))

/-! ## The minorants (16) and the quadratics (17) -/

def zero : Entry := ⟨0, 0, 0, 0⟩

/-- `P_(i+1)` as a rational number. -/
def Leaf.price (l : Leaf) (L : ℤ) (i : ℕ) : ℚ := (l.entries.getD i zero).P / (unit * L)

/-- (16) at both ends of piece `i`, for `R_(j+1)`. -/
def Interval.minorantOk (I : Interval) (l : Leaf) (j i : ℕ) : Bool :=
  let w : ℚ := 1 / ((j + 1) * (j + 2)) - (l.price I.lcm j - l.price I.lcm (j + 1))
  let s : ℚ := l.slope.getD j 0 / unit
  let r : ℚ := l.intercept.getD j 0 / unit * I.V
  let p := I.pieces.getD i ⟨0, false⟩
  [i, i + 1].all fun q => let z := I.knots.getD q 0
    decide (s * z + r ≤ w * p.line z)

/-- A convex quadratic `A x^2 + B x + C` is nonnegative on `[lo, hi]`. -/
def quadOk (lo hi A B C : ℚ) : Bool :=
  decide (0 ≤ A) &&
  ((decide (0 ≤ 2 * A * lo + B) && decide (0 ≤ A * lo ^ 2 + B * lo + C)) ||
   (decide (2 * A * hi + B ≤ 0) && decide (0 ≤ A * hi ^ 2 + B * hi + C)) ||
   (decide (0 < A) && decide (B ^ 2 ≤ 4 * A * C)))

/-- (17) for `m = x.m`. -/
def Interval.quadraticOk (I : Interval) (p : Params) (l : Leaf) (x : Entry) : Bool :=
  let th : ℚ := 2 * edFuel 8 x.m / x.m
  let kappa : ℚ := (p.a - 2 + th) / x.m + 2 * (x.P / (unit * I.lcm))
    - ((l.slope.drop (x.m - 1)).sum + l.intercept.sum : ℤ) / unit - p.u
  quadOk I.lo I.hi (x.h / unit * th / x.m) (p.c - kappa) (2 * p.c)

/-! ## Trees -/

/-- The allowed interval of breakpoints for each of `R_1, ..., R_J`. -/
abbrev Box := List (ℕ × ℕ)

def Box.below (b : Box) (j k : ℕ) : Box :=
  b.mapIdx fun i r => if i ≤ j then (r.1, min r.2 k) else r

def Box.above (b : Box) (j k : ℕ) : Box :=
  b.mapIdx fun i r => if j ≤ i then (max r.1 k, r.2) else r

def Interval.leafOk (I : Interval) (p : Params) (b : Box) (l : Leaf) : Bool :=
  l.pricesOk I.lcm p.n && decide (l.slope.length = p.J) && decide (l.intercept.length = p.J) &&
    (List.range p.J).all (fun j => let r := b.getD j (0, 0)
      decide (r.1 < r.2) && decide (r.2 ≤ I.pieces.length) &&
        (List.range' r.1 (r.2 - r.1)).all (I.minorantOk l j)) &&
    l.entries.all (I.quadraticOk p l)

def Interval.treeOk (I : Interval) (p : Params) : Box → Tree → Bool
  | b, .leaf l => I.leafOk p b l
  | b, .node j k s t => decide (j < p.J) && I.treeOk p (b.below j k) s && I.treeOk p (b.above j k) t

def piecesOk : List ℚ → List Piece → Bool
  | [_], [] => true
  | x :: y :: l, p :: ps => p.ok x y && piecesOk (y :: l) ps
  | _, _ => false

def Interval.ok (I : Interval) (p : Params) : Bool :=
  decide (0 ≤ I.lo) && decide (I.hi ≤ 1) && decide (0 < I.V) && decide (I.V * (2 + I.hi) = I.hi) &&
    decide (0 < I.lcm) && decide (I.knots.head? = some 0) && decide (I.knots.getLast? = some I.V) &&
    piecesOk I.knots I.pieces &&
    I.treeOk p (List.replicate p.J (0, I.pieces.length)) I.tree

/-- The intervals cover `[0, 1]`. -/
def coverOk : ℚ → List Interval → Bool
  | x, [] => decide (x = 1)
  | x, I :: l => decide (I.lo = x) && coverOk I.hi l

end Sixteenth
