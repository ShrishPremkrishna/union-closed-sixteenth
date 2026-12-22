import Sixteenth.Check
import Sixteenth.Transfer

/-! What a passing certificate implies over the real numbers. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

/-! ## Prices with finite support -/

/-- If `t_j = j (j + 1) (P_j - P_(j+1))` and `P` vanishes from `n` on, then `P` is the tail of `t`. -/
lemma tail_telescope {P : ℕ → ℝ} {n : ℕ} (hP : ∀ m, n ≤ m → P m = 0) {m : ℕ} (hm : 1 ≤ m) :
    tail (fun j => j * (j + 1) * (P j - P (j + 1))) m = P m := by
  have h1 : ∀ j, (if m ≤ j then ((j : ℝ) * (j + 1) * (P j - P (j + 1))) / (j * (j + 1)) else 0)
      = if m ≤ j then P j - P (j + 1) else 0 := fun j => by
    split_ifs with h
    · have : (0 : ℝ) < j := by exact_mod_cast hm.trans h
      field_simp
    · rfl
  unfold tail
  simp only [h1]
  rw [tsum_eq_sum (s := range (max m n)) (fun j hj => by
    have : max m n ≤ j := by simpa using hj
    rw [hP j (by omega), hP (j + 1) (by omega)]; simp)]
  have h2 : ∀ k, m ≤ k → ∑ j ∈ range k, (if m ≤ j then P j - P (j + 1) else 0) = P m - P k :=
    fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => rw [sub_self]; exact sum_eq_zero fun j hj => ite_eq_right (not_le.2 (mem_range.1 hj))
      | succ k hk ih => rw [sum_range_succ, ih, ite_eq_left hk]; ring
  rw [h2 _ (le_max_left _ _), hP _ (le_max_right _ _), sub_zero]

/-! ## Reading the lists -/

lemma pairsOk_get {L : ℤ} {l : List Entry} (h : pairsOk L l = true) :
    ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → pairOk L l[i] l[j] = true := by
  have : l.Pairwise fun x y => pairOk L x y = true := by
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x l ih =>
      simp only [pairsOk, Bool.and_eq_true, List.all_eq_true] at h
      exact List.pairwise_cons.2 ⟨h.1, ih h.2⟩
  exact List.pairwise_iff_getElem.1 this

lemma stepsOk_get {L : ℤ} {l : List Entry} (h : stepsOk L l = true) :
    ∀ i (hi : i + 1 < l.length), stepOk L l[i] l[i + 1] = true := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi
    cases l with
    | nil => simp at hi
    | cons y l =>
      simp only [stepsOk, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- The entry for `m`, counted from `1`. -/
def Leaf.entry (l : Leaf) (m : ℕ) : Entry := l.entries.getD (m - 1) zero

/-- `P_m`, `g_m`, `h_m` as real numbers. -/
noncomputable def Leaf.pr (l : Leaf) (L : ℤ) (m : ℕ) : ℝ := (l.entry m).P / (unit * L)
noncomputable def Leaf.gr (l : Leaf) (m : ℕ) : ℝ := (l.entry m).g / unit
noncomputable def Leaf.hr (l : Leaf) (m : ℕ) : ℝ := (l.entry m).h / unit
noncomputable def Leaf.tr (l : Leaf) (L : ℤ) (j : ℕ) : ℝ :=
  j * (j + 1) * (l.pr L j - l.pr L (j + 1))

lemma unit_pos : (0 : ℝ) < (unit : ℤ) := by norm_num [unit]

/-- Everything that `pricesOk` says, entry by entry. -/
structure Leaf.Reads (l : Leaf) (L : ℤ) (n : ℕ) : Prop where
  mem : ∀ m, 1 ≤ m → m ≤ n → l.entry m ∈ l.entries
  m_eq : ∀ m, 1 ≤ m → m ≤ n → (l.entry m).m = m
  late : ∀ m, n ≤ m → (l.entry m).P = 0 ∧ (l.entry m).g = 0 ∧ (l.entry m).h = 0
  one : ∀ m, 1 ≤ m → m ≤ n → entryOk (l.entry m) = true
  step : ∀ m, 1 ≤ m → m < n → stepOk L (l.entry m) (l.entry (m + 1)) = true
  pair : ∀ k m, 1 ≤ k → k < m → m ≤ n → pairOk L (l.entry k) (l.entry m) = true

lemma Leaf.reads {l : Leaf} {L : ℤ} {n : ℕ} (hn : 1 ≤ n) (h : l.pricesOk L n = true) :
    l.Reads L n := by
  simp only [Leaf.pricesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hlen : l.entries.length = n := by have := congrArg List.length h1; simpa using this
  have hget : ∀ m (hm : 1 ≤ m) (hm' : m ≤ n),
      l.entry m = l.entries[m - 1]'(by omega) := fun m hm hm' => by
    unfold Leaf.entry; exact List.getD_eq_getElem _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hm'; rw [hget m hm hm']; exact List.getElem_mem _
  · intro m hm hm'
    rw [hget m hm hm']
    have e := List.getElem_of_eq h1 (i := m - 1) (by simp; omega)
    rw [List.getElem_map, List.getElem_range'] at e
    omega
  · intro m hm
    rcases hm.eq_or_lt with rfl | hlt
    · have hne : l.entries ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at h5
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h5
      have : l.entry n = l.entries.getLast hne := by
        rw [hget n hn le_rfl, List.getLast_eq_getElem]; simp only [hlen]
      rw [this]; exact ⟨h5.1.1, h5.1.2, h5.2⟩
    · have : l.entry m = zero := by
        unfold Leaf.entry; exact List.getD_eq_default _ _ (by omega)
      rw [this]; exact ⟨rfl, rfl, rfl⟩
  · intro m hm hm'; rw [hget m hm hm']; exact h2 _ (List.getElem_mem _)
  · intro m hm hm'
    rw [hget m hm hm'.le, hget (m + 1) (by omega) hm']
    have := stepsOk_get h4 (m - 1) (by omega)
    simp only [show m - 1 + 1 = m by omega] at this
    simpa using this
  · intro k m hk hkm hm
    rw [hget k hk (by omega), hget m (by omega) hm]
    exact pairsOk_get h3 _ _ _ _ (by omega)

section
variable {l : Leaf} {L : ℤ} {n : ℕ}

lemma Leaf.pr_late (h : l.Reads L n) {m : ℕ} (hm : n ≤ m) : l.pr L m = 0 := by
  simp [Leaf.pr, (h.late m hm).1]
lemma Leaf.gr_late (h : l.Reads L n) {m : ℕ} (hm : n ≤ m) : l.gr m = 0 := by
  simp [Leaf.gr, (h.late m hm).2.1]
lemma Leaf.hr_late (h : l.Reads L n) {m : ℕ} (hm : n ≤ m) : l.hr m = 0 := by
  simp [Leaf.hr, (h.late m hm).2.2]

lemma Leaf.pr_step (h : l.Reads L n) (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ l.tr L m ∧ l.tr L m ≤ 1 := by
  have hu := unit_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rcases lt_or_ge m n with hlt | hge
  · have := h.step m hm hlt
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, _⟩ := this
    rw [h.m_eq m hm hlt.le] at h2
    have h1 : ((l.entry (m + 1)).P : ℝ) ≤ (l.entry m).P := by exact_mod_cast h1
    have h2 : (m : ℝ) * (m + 1) * ((l.entry m).P - (l.entry (m + 1)).P) ≤ (unit : ℤ) * L := by
      exact_mod_cast h2
    have e : l.tr L m = (m : ℝ) * (m + 1) * ((l.entry m).P - (l.entry (m + 1)).P)
        / ((unit : ℤ) * L) := by unfold Leaf.tr Leaf.pr; ring
    rw [e]
    refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1)) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]; exact h2
  · rw [Leaf.tr, Leaf.pr_late h hge, Leaf.pr_late h (by omega : n ≤ m + 1)]; simp

lemma Leaf.pr_anti (h : l.Reads L n) (hL : 0 < L) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    l.pr L m ≤ l.pr L k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    refine le_trans ?_ ih
    have h1 := (Leaf.pr_step h hL (hk.trans hkm)).1
    have hm : (0 : ℝ) < m := by exact_mod_cast hk.trans hkm
    unfold Leaf.tr at h1
    have := nonneg_of_mul_nonneg_right h1 (by positivity)
    linarith

lemma Leaf.tail_eq (h : l.Reads L n) {m : ℕ} (hm : 1 ≤ m) : tail (l.tr L) m = l.pr L m :=
  tail_telescope (fun _ hk => Leaf.pr_late h hk) hm

lemma Leaf.gh_mem (h : l.Reads L n) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ l.gr m ∧ 0 ≤ l.hr m ∧ l.hr m ≤ 1 := by
  have hu := unit_pos
  rcases le_or_gt m n with hle | hgt
  · have := h.one m hm hle
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    unfold Leaf.gr Leaf.hr
    refine ⟨div_nonneg (by exact_mod_cast h1) hu.le, div_nonneg (by exact_mod_cast h2) hu.le, ?_⟩
    rw [div_le_one hu]; exact_mod_cast h3
  · rw [Leaf.gr_late h hgt.le, Leaf.hr_late h hgt.le]; simp

/-- The prices of a leaf satisfy the conditions of the transfer inequality. -/
theorem Leaf.prices (h : l.Reads L n) (hL : 0 < L) (hn : n < 128) :
    Prices (l.tr L) l.gr l.hr := by
  have hu := unit_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨fun j hj => Leaf.pr_step h hL hj, fun m hm => (Leaf.gh_mem h hm).1,
    fun m hm => (Leaf.gh_mem h hm).2, ?_, ?_, ?_⟩
  · intro k m hk hkm
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
      refine le_trans ?_ ih
      have hm : 1 ≤ m := hk.trans hkm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rcases lt_or_ge m n with hlt | hge
      · have := h.step m hm hlt
        simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at this
        have h1 := this.2
        rw [h.m_eq m hm hlt.le, h.m_eq (m + 1) (by omega) hlt] at h1
        have h1 : ((l.entry (m + 1)).h : ℝ) * m ≤ (l.entry m).h * (m + 1) := by exact_mod_cast h1
        rw [div_le_div_iff₀ (by positivity) hm']
        unfold Leaf.hr; push_cast
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h1 hu.le
      · rw [Leaf.hr_late h (by omega : n ≤ m + 1), zero_div]
        exact div_nonneg (Leaf.gh_mem h hm).2.1 hm'.le
  · intro k m hk hkm
    rw [Leaf.tail_eq h hk, Leaf.tail_eq h (by omega : 1 ≤ m)]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hm' : (0 : ℝ) < m := by exact_mod_cast (hk.trans hkm.le)
    rcases le_or_gt m n with hle | hgt
    · have := h.pair k m hk hkm hle
      simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq] at this
      have h1 := this.1
      rw [h.m_eq k hk (by omega), h.m_eq m (by omega) hle] at h1
      have h1 : ((l.entry m).g : ℝ) * L * (m - k)
          ≤ k * m * ((l.entry k).P - (l.entry m).P) := by exact_mod_cast h1
      have e1 : l.gr m * (1 / (k : ℝ) - 1 / m)
          = ((l.entry m).g : ℝ) * L * (m - k) / ((unit : ℤ) * L * (k * m)) := by
        unfold Leaf.gr; field_simp
      have e2 : l.pr L k - l.pr L m = k * m * ((l.entry k).P - (l.entry m).P)
          / ((unit : ℤ) * L * (k * m)) := by unfold Leaf.pr; field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · rw [Leaf.gr_late h hgt.le, zero_mul]
      exact sub_nonneg.2 (Leaf.pr_anti h hL hk hkm.le)
  · intro d k m e hd hk he hres
    have h2 : 2 * k ≤ m := by
      have : 2 ≤ 2 ^ d := by calc 2 = 2 ^ 1 := rfl
                               _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      calc 2 * k ≤ (2 ^ d + 1 - e) * k := Nat.mul_le_mul_right k (by omega)
        _ ≤ m := hres
    have hkm : k < m := by omega
    rw [Leaf.tail_eq h hk, Leaf.tail_eq h (by omega : 1 ≤ m)]
    rcases le_or_gt m n with hle | hgt
    · have := h.pair k m hk hkm hle
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
        decide_eq_true_eq] at this
      have h3 := this.2
      rw [h.m_eq k hk (by omega), h.m_eq m (by omega) hle] at h3
      have hb : ∀ a b : ℕ, a ≤ b → Nat.ble a b ≠ false := fun a b hab => by
        rw [Nat.ble_eq_true_of_le hab]; simp
      have h4 := h3.resolve_left (hb _ _ h2)
      have hd6 : d ≤ 6 := by
        by_contra hc
        have : 2 ^ 7 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : 2 ^ d ≤ m := calc 2 ^ d ≤ 2 ^ d + 1 - e := by omega
          _ ≤ (2 ^ d + 1 - e) * k := Nat.le_mul_of_pos_right _ hk
          _ ≤ m := hres
        omega
      have hdm : d ∈ [1, 2, 3, 4, 5, 6] := by simp; omega
      have hem : e ∈ [0, 1] := by simp; omega
      have h5 := (h4 d hdm e hem).resolve_left (hb _ _ hres)
      have h5 : 2 * (d : ℝ) * (l.entry m).h * L
          ≤ m * ((l.entry k).P - (l.entry m).P) + e * (l.entry m).g * L := by exact_mod_cast h5
      have e1 : 2 * (d : ℝ) * l.hr m = 2 * (d : ℝ) * (l.entry m).h * L / ((unit : ℤ) * L) := by
        unfold Leaf.hr; field_simp
      have e2 : m * (l.pr L k - l.pr L m) + e * l.gr m
          = (m * ((l.entry k).P - (l.entry m).P) + e * (l.entry m).g * L) / ((unit : ℤ) * L) := by
        unfold Leaf.pr Leaf.gr; field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h5 (by positivity)
    · rw [Leaf.gr_late h hgt.le, Leaf.hr_late h hgt.le]
      have := Leaf.pr_anti h hL hk hkm.le
      have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith

end

/-! ## Minorants and quadratics -/

/-- The line of a piece over the reals. -/
noncomputable def Piece.lineR (p : Piece) (z : ℝ) : ℝ :=
  if p.corner then ((p.k : ℝ) - 2) * z + 1 / 2 ^ (p.k + 1) else p.k * z

lemma Piece.cast_line (p : Piece) (z : ℚ) : ((p.line z : ℚ) : ℝ) = p.lineR z := by
  unfold Piece.line Piece.lineR; split_ifs <;> push_cast <;> rfl

lemma affine_between {a b x y z : ℝ} (hx : 0 ≤ a * x + b) (hy : 0 ≤ a * y + b) (h1 : x ≤ z)
    (h2 : z ≤ y) : 0 ≤ a * z + b := by
  rcases le_total 0 a with ha | ha <;> nlinarith

/-- `sigma_(j+1)`, `tau_(j+1)` as real numbers. -/
noncomputable def Leaf.sr (l : Leaf) (j : ℕ) : ℝ := l.slope.getD j 0 / unit
noncomputable def Leaf.ir (l : Leaf) (j : ℕ) : ℝ := l.intercept.getD j 0 / unit

lemma Leaf.cast_price (l : Leaf) (L : ℤ) (i : ℕ) :
    ((l.price L i : ℚ) : ℝ) = l.pr L (i + 1) := by
  unfold Leaf.price Leaf.pr Leaf.entry; push_cast; rfl

noncomputable def Interval.knot (I : Interval) (i : ℕ) : ℝ := (I.knots.getD i 0 : ℚ)

lemma minorant_sound {I : Interval} {l : Leaf} {j i : ℕ} (h : I.minorantOk l j i = true) {z : ℝ}
    (h1 : I.knot i ≤ z) (h2 : z ≤ I.knot (i + 1)) :
    l.sr j * z + l.ir j * I.V ≤
      (1 / (((j : ℝ) + 1) * (j + 2)) - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2)))
        * (I.pieces.getD i ⟨0, false⟩).lineR z := by
  simp only [Interval.minorantOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨ha, hb⟩ := h
  have ha := (Rat.cast_le (K := ℝ)).2 ha
  have hb := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at ha hb
  simp only [Leaf.cast_price, Piece.cast_line] at ha hb
  set w : ℝ := 1 / (((j : ℝ) + 1) * (j + 2)) - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2))
  have hs : ((l.slope.getD j 0 : ℤ) : ℝ) / (unit : ℤ) = l.sr j := rfl
  have hr : ((l.intercept.getD j 0 : ℤ) : ℝ) / (unit : ℤ) = l.ir j := rfl
  change _ * I.knot i + _ ≤ w * Piece.lineR _ (I.knot i) at ha
  change _ * I.knot (i + 1) + _ ≤ w * Piece.lineR _ (I.knot (i + 1)) at hb
  rw [hs, hr] at ha hb
  unfold Piece.lineR at ha hb ⊢
  split_ifs at ha hb ⊢ with hc
  · have := affine_between (a := w * (((I.pieces.getD i ⟨0, false⟩).k : ℝ) - 2) - l.sr j)
      (b := w * (1 / 2 ^ ((I.pieces.getD i ⟨0, false⟩).k + 1)) - l.ir j * I.V)
      (by linarith) (by linarith) h1 h2
    linarith
  · have := affine_between (a := w * ((I.pieces.getD i ⟨0, false⟩).k : ℝ) - l.sr j)
      (b := - (l.ir j * I.V)) (by linarith) (by linarith) h1 h2
    linarith

lemma quad_sound {lo hi A B C : ℚ} (h : quadOk lo hi A B C = true) {x : ℝ} (h1 : (lo : ℝ) ≤ x)
    (h2 : x ≤ hi) : 0 ≤ (A : ℝ) * x ^ 2 + B * x + C := by
  simp only [quadOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hA, h⟩ := h
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast hA
  rcases h with (⟨h3, h4⟩ | ⟨h3, h4⟩) | h3
  · have h3 : (0 : ℝ) ≤ 2 * A * lo + B := by exact_mod_cast h3
    have h4 : (0 : ℝ) ≤ A * lo ^ 2 + B * lo + C := by exact_mod_cast h4
    have e : (A : ℝ) * x ^ 2 + B * x + C = (A * lo ^ 2 + B * lo + C)
        + (x - lo) * (2 * A * lo + B) + A * (x - lo) ^ 2 := by ring
    have := mul_nonneg (sub_nonneg.2 h1) h3
    rw [e]; positivity
  · have h3 : 2 * (A : ℝ) * hi + B ≤ 0 := by exact_mod_cast h3
    have h4 : (0 : ℝ) ≤ A * hi ^ 2 + B * hi + C := by exact_mod_cast h4
    have e : (A : ℝ) * x ^ 2 + B * x + C = (A * hi ^ 2 + B * hi + C)
        + (hi - x) * (-(2 * A * hi + B)) + A * (hi - x) ^ 2 := by ring
    have := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 h3)
    rw [e]; positivity
  · have hpos : (0 : ℝ) < A := by exact_mod_cast h3.1
    have h3 : (B : ℝ) ^ 2 ≤ 4 * A * C := by exact_mod_cast h3.2
    have : 0 ≤ 4 * (A : ℝ) * (A * x ^ 2 + B * x + C) := by nlinarith [sq_nonneg (2 * A * x + B)]
    exact nonneg_of_mul_nonneg_right this (by positivity)

/-! ## Trees -/

/-- The positions `z` lie in the box. -/
def Sat (I : Interval) (b : Box) (z : ℕ → ℝ) : Prop :=
  ∀ i (h : i < b.length), I.knot b[i].1 ≤ z i ∧ z i ≤ I.knot b[i].2

lemma tree_sound {I : Interval} {p : Params} {z : ℕ → ℝ} (hz : ∀ i j, i ≤ j → j < p.J → z i ≤ z j)
    (T : Tree) : ∀ b : Box, b.length = p.J → I.treeOk p b T = true → Sat I b z →
      ∃ (b' : Box) (l : Leaf), b'.length = p.J ∧ Sat I b' z ∧ I.leafOk p b' l = true := by
  induction T with
  | leaf l => intro b hb h hs; exact ⟨b, l, hb, hs, h⟩
  | node j k s t ihs iht =>
    intro b hb h hs
    simp only [Interval.treeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, h1⟩, h2⟩ := h
    rcases le_total (z j) (I.knot k) with hle | hle
    · refine ihs (b.below j k) (by simp [Box.below, hb]) h1 fun i hi => ?_
      have hi' : i < b.length := by simpa [Box.below] using hi
      obtain ⟨h3, h4⟩ := hs i hi'
      simp only [Box.below, List.getElem_mapIdx]
      split_ifs with hij
      · refine ⟨h3, ?_⟩
        rcases min_choice b[i].2 k with h5 | h5 <;> simp only [h5]
        · exact h4
        · exact (hz i j hij hj).trans hle
      · exact ⟨h3, h4⟩
    · refine iht (b.above j k) (by simp [Box.above, hb]) h2 fun i hi => ?_
      have hi' : i < b.length := by simpa [Box.above] using hi
      obtain ⟨h3, h4⟩ := hs i hi'
      simp only [Box.above, List.getElem_mapIdx]
      split_ifs with hij
      · refine ⟨?_, h4⟩
        rcases max_choice b[i].1 k with h5 | h5 <;> simp only [h5]
        · exact h3
        · exact hle.trans (hz j i hij (hb ▸ hi'))
      · exact ⟨h3, h4⟩

lemma knot_between {K : ℕ → ℝ} {z : ℝ} {a : ℕ} : ∀ {b : ℕ}, a < b → K a ≤ z → z ≤ K b →
    ∃ i, a ≤ i ∧ i < b ∧ K i ≤ z ∧ z ≤ K (i + 1) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro h1 h2; exact ⟨a, le_rfl, Nat.lt_succ_self a, h1, h2⟩
  | succ b hab ih =>
    intro h1 h2
    rcases le_total (K b) z with h | h
    · exact ⟨b, by omega, by omega, h, h2⟩
    · obtain ⟨i, h3, h4, h5⟩ := ih h1 h
      exact ⟨i, h3, by omega, h5⟩

lemma pieces_sound : ∀ {ks : List ℚ} {ps : List Piece}, piecesOk ks ps = true →
    ks.length = ps.length + 1 ∧ ∀ i < ps.length,
      (ps.getD i ⟨0, false⟩).ok (ks.getD i 0) (ks.getD (i + 1) 0) = true := by
  intro ks
  induction ks with
  | nil => intro ps h; simp [piecesOk] at h
  | cons x ks ih =>
    intro ps h
    cases ks with
    | nil => cases ps with
      | nil => simp
      | cons p ps => simp [piecesOk] at h
    | cons y ks => cases ps with
      | nil => simp [piecesOk] at h
      | cons p ps =>
        simp only [piecesOk, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := ih h.2
        refine ⟨by simpa using h1, fun i hi => ?_⟩
        cases i with
        | zero => simpa using h.1
        | succ i => simpa using h2 i (by simpa using hi)

end Sixteenth
