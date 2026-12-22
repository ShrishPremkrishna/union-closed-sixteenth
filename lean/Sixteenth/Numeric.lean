import Mathlib

/-!
# Sections 7 and 8 as statements about real sequences

Positions are counted from `0`, so `j` here is `j + 1` in the paper. For the family on the points
that are left after `j` deletions, `f j` is its density and `T j` its normalized score. `b j`,
`s j`, `v j` belong to the layer of the next point.
-/

open Finset

namespace Sixteenth

/-- Everything Sections 7 and 8 use about a family with `w` residual points. `e` bounds the density
of the members disjoint from them. -/
structure Trace (w : ℕ) (e : ℝ) (f T b s v : ℕ → ℝ) : Prop where
  f_rec : ∀ j < w, f j = (f (j + 1) + b j) / 2
  T_rec : ∀ j < w, T j = (T (j + 1) + s j + b j - f (j + 1)) / 2
  f_end : 0 ≤ f w ∧ f w ≤ e
  T_end : T w = 0
  b_le : ∀ j < w, b j ≤ v j
  simple : ∀ j < w, 3 * b j - v j ≤ s j
  low : ∀ j < w, 1 / 2 * b j - s j ≤ 47 / 2000
  main : ∀ j < w, 3 / 2 * b j - s j ≤ 487 / 10000
  fourth : ∀ j < w, 1231 / 519 * b j - s j ≤ 49 / 2076 + 133 / 346 * v j
  v_nonneg : ∀ j < w, 0 ≤ v j
  dyadic : ∀ j < w, ∃ k : ℕ, v j = k / 2 ^ (w - 1 - j) ∧ 3 * k < 2 ^ (w - 1 - j)
  /-- Lemma 14. -/
  cut : ∀ j < w, T j ≤ 3 / 4 * (2 ^ j - 1) * (1 / 3 - v j)
  /-- `S_* ≤ 0`. -/
  star : T 1 + s 0 ≤ 0

section
variable {w : ℕ} {e : ℝ} {f T b s v : ℕ → ℝ}

/-- One layer from the fifth on, with the cut `a` at this position. Here `x`, `y` are the
coefficients before the layer. -/
lemma Trace.step (h : Trace w e f T b s v) {j : ℕ} (hj : j < w) {x y a : ℝ} (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hx : 4 * (y + a) ≤ x) :
    x * f j - y * T j ≤ ((x + (y + a)) * f (j + 1) - (y + a) * T (j + 1)) / 2
      + ((x - 3 * (y + a) - a * (3 / 2 * (2 ^ j - 1))) * v j + a * (3 / 2 * (2 ^ j - 1)) / 3) / 2 := by
  have h1 := h.f_rec j hj
  have h2 := h.T_rec j hj
  have h3 := mul_le_mul_of_nonneg_left (h.cut j hj) ha
  have h4 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (h.b_le j hj))
  have h5 := mul_nonneg (add_nonneg hy ha) (sub_nonneg.2 (h.simple j hj))
  have e1 : x * f j - y * T j = x * f j - (y + a) * T j + a * T j := by ring
  rw [e1, h1, h2]
  rw [h2] at h3
  nlinarith

lemma Trace.v_third (h : Trace w e f T b s v) {j : ℕ} (hj : j < w) :
    v j ≤ (1 - 1 / 2 ^ (w - 1 - j)) / 3 := by
  obtain ⟨k, h1, h2⟩ := h.dyadic j hj
  have h3 : 3 * (k : ℝ) + 1 ≤ 2 ^ (w - 1 - j) := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ (w - 1 - j) := by positivity
  rw [h1, div_le_iff₀ hp]
  have : (1 - 1 / 2 ^ (w - 1 - j)) / 3 * (2 : ℝ) ^ (w - 1 - j) = (2 ^ (w - 1 - j) - 1) / 3 := by
    field_simp
  rw [this]; linarith

lemma Trace.v_le (h : Trace w e f T b s v) {j : ℕ} (hj : j < w) : v j ≤ 1 / 3 := by
  refine (h.v_third hj).trans ?_
  have : (0 : ℝ) ≤ 1 / 2 ^ (w - 1 - j) := by positivity
  linarith

/-- The last `n` layers without cuts. The error term is the one of Section 8 with every
fractional part replaced by `1/3`. -/
lemma Trace.tail (h : Trace w e f T b s v) (he : e ≤ 1) {g : ℝ} (hg : 0 ≤ g) :
    ∀ n j : ℕ, j + n = w → ∀ x : ℝ, 4 * g ≤ x →
      x * f j - g * T j ≤ (x - 2 * g) / 3
        + (2 * (x + n * g) + 2 * g - n * (x - 3 * g) - g * (n * (n - 1) / 2)) / 3 / 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro j hj x hx
    have : j = w := by omega
    subst this
    rw [h.T_end]
    have h1 : x * f j ≤ x * 1 := mul_le_mul_of_nonneg_left (h.f_end.2.trans he) (by linarith)
    simp; linarith
  | succ n ih =>
    intro j hj x hx
    have hjw : j < w := by omega
    have h1 := h.step hjw (x := x) (y := g) (a := 0) hg le_rfl (by linarith)
    have h2 := ih (j + 1) (by omega) (x + g) (by linarith)
    have h3 := h.v_third hjw
    rw [show w - 1 - j = n by omega] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x - 3 * g)
    simp only [add_zero, zero_mul, sub_zero, zero_div] at h1
    refine h1.trans ?_
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have e1 : ((x - 2 * g) / 3 + (2 * (x + (n + 1 : ℕ) * g) + 2 * g - (n + 1 : ℕ) * (x - 3 * g)
          - g * ((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) / 2)) / 3 / 2 ^ (n + 1))
        = ((x + g - 2 * g) / 3 + (2 * (x + g + n * g) + 2 * g - n * (x + g - 3 * g)
          - g * (n * (n - 1) / 2)) / 3 / 2 ^ n) / 2
          + (x - 3 * g) * ((1 - 1 / 2 ^ n) / 3) / 2 := by
      rw [pow_succ]; push_cast; field_simp; ring
    rw [e1]; linarith

/-! ## Finitely many layers, computed -/

/-- `K_i / 1`, for position `j`. -/
def bigK (j : ℕ) : ℚ := 3 / 2 * (2 ^ j - 1)

/-- The upper bound obtained from the last `n` layers, starting at position `j`. -/
def bnd (a : ℕ → ℚ) (e : ℚ) : ℕ → ℕ → ℚ → ℚ → ℚ
  | 0, _, x, _ => x * e
  | n + 1, j, x, y =>
    bnd a e n (j + 1) (x + (y + a j)) (y + a j) / 2
      + ((x - 3 * (y + a j) - a j * bigK j) * ((2 ^ n / 3 : ℕ) / 2 ^ n) + a j * bigK j / 3) / 2

/-- The side conditions `C_j ≥ γ_j` and `Λ_j ≥ 0`. -/
def good (a : ℕ → ℚ) : ℕ → ℕ → ℚ → ℚ → Bool
  | 0, _, x, _ => decide (0 ≤ x)
  | n + 1, j, x, y => decide (0 ≤ y) && decide (0 ≤ a j) && decide (4 * (y + a j) ≤ x) &&
      decide (0 ≤ x - 3 * (y + a j) - a j * bigK j) && good a n (j + 1) (x + (y + a j)) (y + a j)

lemma Trace.bound (h : Trace w e f T b s v) {a : ℕ → ℚ} {e' : ℚ} (he : e ≤ e') :
    ∀ n j : ℕ, j + n = w → ∀ x y : ℚ, good a n j x y = true →
      (x : ℝ) * f j - y * T j ≤ (bnd a e' n j x y : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro j hj x y hg
    have : j = w := by omega
    subst this
    simp only [good, decide_eq_true_eq] at hg
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast hg
    rw [h.T_end, bnd]; push_cast
    have := mul_le_mul_of_nonneg_left (h.f_end.2.trans he) hx
    linarith
  | succ n ih =>
    intro j hj x y hg
    have hjw : j < w := by omega
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
    have h1 : (0 : ℝ) ≤ y := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a j := by exact_mod_cast h2
    have h3 : 4 * ((y : ℝ) + a j) ≤ x := by exact_mod_cast h3
    have h4 := (Rat.cast_le (K := ℝ)).2 h4
    unfold bigK at h4
    push_cast at h4
    have h6 := h.step hjw h1 h2 h3
    have h7 := ih (j + 1) (by omega) _ _ h5
    obtain ⟨k, hk1, hk2⟩ := h.dyadic j hjw
    rw [show w - 1 - j = n by omega] at hk1 hk2
    have h8 : v j ≤ ((2 ^ n / 3 : ℕ) : ℝ) / 2 ^ n := by
      rw [hk1]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h8 h4
    rw [bnd]; unfold bigK; push_cast at h7 ⊢
    linarith

/-! ## The comparison with 1/16 -/

/-- The multipliers of Table 2, by position. -/
def cuts (j : ℕ) : ℚ :=
  if j = 4 then 55 / 1000 else if j = 5 then 47 / 1000 else if j = 6 then 34 / 1000
  else if j = 7 then 22 / 1000 else if j = 8 then 14 / 1000 else if j = 9 then 8 / 1000 else 0

/-- `3/2 f_1 - S_*`, split into the first four layers and the rest. `d0`, `d1`, `d2` bound the
first three layers. -/
lemma Trace.first (h : Trace w e f T b s v) (hw : 4 < w) {d0 d1 d2 r : ℝ}
    (h0 : 3 / 2 * b 0 - s 0 ≤ d0) (h1 : 1 / 2 * b 1 - s 1 ≤ d1) (h2 : 3 / 2 * b 2 - s 2 ≤ d2)
    (hr : 4538 / 1000 * f 4 - 1038 / 1000 * T 4 ≤ r) :
    3 / 2 * f 0 - (T 1 + s 0) / 2 ≤ d0 / 2 + d1 / 4 + d2 / 8 + 63 / 400 / 16 + r / 16 := by
  have f0 := h.f_rec 0 (by omega)
  have f1 := h.f_rec 1 (by omega)
  have f2 := h.f_rec 2 (by omega)
  have f3 := h.f_rec 3 (by omega)
  have t1 := h.T_rec 1 (by omega)
  have t2 := h.T_rec 2 (by omega)
  have t3 := h.T_rec 3 (by omega)
  have hc := h.cut 3 (by omega)
  have h4 := h.fourth 3 (by omega)
  norm_num at f0 f1 f2 f3 t1 t2 t3 hc
  linarith

/-- `w ≥ 14`. -/
lemma Trace.long (h : Trace w e f T b s v) (he : e ≤ 1) (hw : 14 ≤ w) : f 0 < 1 / 16 := by
  obtain ⟨n, hn, hn4⟩ : ∃ n, 10 + n = w ∧ 4 ≤ n := ⟨w - 10, by omega, by omega⟩
  have ht := h.tail he (g := 1218 / 1000) (by norm_num) n 10 hn (11569 / 1000) (by norm_num)
  have hneg : (2 * (11569 / 1000 + n * (1218 / 1000)) + 2 * (1218 / 1000)
      - n * (11569 / 1000 - 3 * (1218 / 1000)) - 1218 / 1000 * (n * (n - 1) / 2) : ℝ) / 3 / 2 ^ n
      ≤ 0 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    refine div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
      (by positivity)
    nlinarith
  have v4 := h.v_le (j := 4) (by omega)
  have v5 := h.v_le (j := 5) (by omega)
  have v6 := h.v_le (j := 6) (by omega)
  have v7 := h.v_le (j := 7) (by omega)
  have v8 := h.v_le (j := 8) (by omega)
  have v9 := h.v_le (j := 9) (by omega)
  have s4 := h.step (j := 4) (by omega) (x := 4538 / 1000) (y := 1038 / 1000) (a := 55 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have s5 := h.step (j := 5) (by omega) (x := 5631 / 1000) (y := 1093 / 1000) (a := 47 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have s6 := h.step (j := 6) (by omega) (x := 6771 / 1000) (y := 1140 / 1000) (a := 34 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have s7 := h.step (j := 7) (by omega) (x := 7945 / 1000) (y := 1174 / 1000) (a := 22 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have s8 := h.step (j := 8) (by omega) (x := 9141 / 1000) (y := 1196 / 1000) (a := 14 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have s9 := h.step (j := 9) (by omega) (x := 10351 / 1000) (y := 1210 / 1000) (a := 8 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at s4 s5 s6 s7 s8 s9 ht
  have key := h.first (by omega) (h.main 0 (by omega)) (h.low 1 (by omega)) (h.main 2 (by omega))
    (r := 9121 / 12000) (by linarith)
  have := h.star
  linarith

/-- The bound for the layers from the fifth on, for `w ≤ 13`. -/
lemma Trace.rest (h : Trace w e f T b s v) {e' : ℚ} (he : e ≤ e') (a : ℕ → ℚ) (n : ℕ)
    (hn : 4 + n = w) (hg : good a n 4 (4538 / 1000) (1038 / 1000) = true) :
    4538 / 1000 * f 4 - 1038 / 1000 * T 4 ≤ (bnd a e' n 4 (4538 / 1000) (1038 / 1000) : ℚ) := by
  have := h.bound he n 4 hn _ _ hg
  push_cast at this ⊢; exact this

/-- `w = 13`, and `7 ≤ w ≤ 12` if there are pairs. -/
lemma Trace.short (h : Trace w e f T b s v) {e' : ℚ} (he : e ≤ e') {a : ℕ → ℚ} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 4 + n = w) (hg : good a n 4 (4538 / 1000) (1038 / 1000) = true)
    (hb : 487 / 10000 / 2 + 47 / 2000 / 4 + 487 / 10000 / 8 + 63 / 400 / 16
      + bnd a e' n 4 (4538 / 1000) (1038 / 1000) / 16 < 3 / 32) : f 0 < 1 / 16 := by
  have h1 := h.rest he a n hn hg
  have key := h.first (by omega) (h.main 0 (by omega)) (h.low 1 (by omega)) (h.main 2 (by omega)) h1
  have hb := (Rat.cast_lt (K := ℝ)).2 hb
  push_cast at hb
  have := h.star
  linarith

/-- The multipliers for `7 ≤ w ≤ 12`: only `α_4` for `w ≤ 8`, and also `α_5` for `w ≥ 9`. -/
def cutsNone (_ : ℕ) : ℚ := 0
def cutsOne (j : ℕ) : ℚ := if j = 4 then 55 / 1000 else 0

lemma Trace.thirteen (h : Trace w e f T b s v) (he : e ≤ 1) (hw : w = 13) : f 0 < 1 / 16 :=
  h.short (e' := 1) (by push_cast; exact he) (a := cuts) (n := 9) (by norm_num) (by omega)
    (by decide +kernel) (by decide +kernel)

lemma Trace.paired (h : Trace w e f T b s v) (he : e ≤ 1 / 2) (h7 : 7 ≤ w) (h12 : w ≤ 12) :
    f 0 < 1 / 16 := by
  have he : e ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact he
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
    w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 := by omega
  · exact h.short he (a := cutsNone) (n := 3) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
  · exact h.short he (a := cutsNone) (n := 4) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
  · exact h.short he (a := cutsOne) (n := 5) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
  · exact h.short he (a := cutsOne) (n := 6) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
  · exact h.short he (a := cutsOne) (n := 7) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
  · exact h.short he (a := cutsOne) (n := 8) (by norm_num) rfl (by decide +kernel) (by decide +kernel)

/-! ## No pairs: rounding -/

/-- A layer whose deficit is a half-integer in units of `2^(-m)`. -/
lemma round_half {m N : ℕ} {x c : ℝ} (z : ℤ) (hz : 2 * (2 ^ m * x) = z) (hx : x ≤ c)
    (hN : 2 * (2 ^ m * c) < N + 1) : x ≤ N / 2 / 2 ^ m := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (z : ℝ) < N + 1 := by
    rw [← hz]; have := mul_le_mul_of_nonneg_left hx hp.le; linarith
  have h2 : z ≤ N := by
    have : z < (N : ℤ) + 1 := by exact_mod_cast h1
    omega
  have h2 : (z : ℝ) ≤ N := by exact_mod_cast h2
  rw [le_div_iff₀ hp]; linarith

/-- The deficits of the first three layers are half-integers. -/
def Integral (w : ℕ) (b s : ℕ → ℝ) : Prop :=
  ∀ j < w, ∃ m k : ℤ, 2 ^ (w - 1 - j) * b j = m ∧ 2 ^ (w - 1 - j) * s j = k

/-- The third column of Table 3, for general roundings `n0`, `n1`, `n2`. -/
lemma Trace.alone (h : Trace w e f T b s v) (hi : Integral w b s) (he : e ≤ 1) (a : ℕ → ℚ)
    (n n0 n1 n2 : ℕ) (hn1 : 1 ≤ n) (hn : 4 + n = w)
    (hg : good a n 4 (4538 / 1000) (1038 / 1000) = true)
    (h0 : 2 * (2 ^ (n + 3) * (487 / 10000 : ℚ)) < n0 + 1)
    (h1 : 2 * (2 ^ (n + 2) * (47 / 2000 : ℚ)) < n1 + 1)
    (h2 : 2 * (2 ^ (n + 1) * (487 / 10000 : ℚ)) < n2 + 1) (D : ℚ)
    (hD : (n0 / 2 + n1 / 2 + n2 / 2 + 2 ^ n * (63 / 400)
      + 2 ^ n * bnd a 1 n 4 (4538 / 1000) (1038 / 1000) : ℚ) ≤ D) :
    2 ^ w * (3 / 2 * f 0 - (T 1 + s 0) / 2) ≤ D := by
  have he : e ≤ ((1 : ℚ) : ℝ) := by push_cast; exact he
  have hr := h.rest he a n hn hg
  have h0 := (Rat.cast_lt (K := ℝ)).2 h0
  have h1 := (Rat.cast_lt (K := ℝ)).2 h1
  have h2 := (Rat.cast_lt (K := ℝ)).2 h2
  have hD := (Rat.cast_le (K := ℝ)).2 hD
  push_cast at h0 h1 h2 hD
  obtain ⟨m0, k0, hm0, hk0⟩ := hi 0 (by omega)
  obtain ⟨m1, k1, hm1, hk1⟩ := hi 1 (by omega)
  obtain ⟨m2, k2, hm2, hk2⟩ := hi 2 (by omega)
  rw [show w - 1 - 0 = n + 3 by omega] at hm0 hk0
  rw [show w - 1 - 1 = n + 2 by omega] at hm1 hk1
  rw [show w - 1 - 2 = n + 1 by omega] at hm2 hk2
  have r0 := round_half (m := n + 3) (N := n0) (3 * m0 - 2 * k0) (by push_cast; rw [← hm0, ← hk0]; ring)
    (h.main 0 (by omega)) h0
  have r1 := round_half (m := n + 2) (N := n1) (m1 - 2 * k1) (by push_cast; rw [← hm1, ← hk1]; ring)
    (h.low 1 (by omega)) h1
  have r2 := round_half (m := n + 1) (N := n2) (3 * m2 - 2 * k2) (by push_cast; rw [← hm2, ← hk2]; ring)
    (h.main 2 (by omega)) h2
  have key := h.first (by omega) r0 r1 r2 hr
  refine le_trans ?_ hD
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hw : (2 : ℝ) ^ w = 16 * 2 ^ n := by rw [← hn, pow_add]; norm_num
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 ^ w)
  refine this.trans_eq ?_
  rw [hw, pow_add, pow_add, pow_add]
  field_simp
  ring

/-- Table 3 for `9 ≤ w ≤ 12` without pairs. -/
lemma Trace.unpaired (h : Trace w e f T b s v) (hi : Integral w b s) (he : e ≤ 1) (h9 : 9 ≤ w)
    (h12 : w ≤ 12) : f 0 < 1 / 16 := by
  have hs := h.star
  obtain rfl | rfl | rfl | rfl : w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 := by omega
  · have := h.alone hi he cutsOne 5 24 6 6 (by norm_num) rfl (by decide +kernel) (by norm_num)
      (by norm_num) (by norm_num) (95799 / 2000) (by decide +kernel)
    norm_num at this; linarith
  · have := h.alone hi he cutsOne 6 49 12 12 (by norm_num) rfl (by decide +kernel) (by norm_num)
      (by norm_num) (by norm_num) (94279 / 1000) (by decide +kernel)
    norm_num at this; linarith
  · have := h.alone hi he cutsOne 7 99 24 24 (by norm_num) rfl (by decide +kernel) (by norm_num)
      (by norm_num) (by norm_num) (75261 / 400) (by decide +kernel)
    norm_num at this; linarith
  · have := h.alone hi he cutsOne 8 199 48 49 (by norm_num) rfl (by decide +kernel) (by norm_num)
      (by norm_num) (by norm_num) (379823 / 1000) (by decide +kernel)
    norm_num at this; linarith

/-- Table 3 for `w = 7` without pairs. -/
lemma Trace.seven (h : Trace 7 e f T b s v) (hi : Integral 7 b s) (he : e ≤ 1) :
    128 * (3 / 2 * f 0 - (T 1 + s 0) / 2) ≤ 1792 / 125 := by
  have := h.alone hi he cutsNone 3 6 1 1 (by norm_num) rfl (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num) (1792 / 125) (by decide +kernel)
  norm_num at this ⊢; linarith

/-- Table 3 for `w = 8` without pairs. -/
lemma Trace.eight (h : Trace 8 e f T b s v) (hi : Integral 8 b s) (he : e ≤ 1) :
    256 * (3 / 2 * f 0 - (T 1 + s 0) / 2) ≤ 638 / 25 := by
  have := h.alone hi he cutsNone 4 12 3 3 (by norm_num) rfl (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num) (638 / 25) (by decide +kernel)
  norm_num at this ⊢; linarith

end

end Sixteenth
