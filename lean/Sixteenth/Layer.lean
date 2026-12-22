import Sixteenth.Sound

/-! Proposition 9: from a passing certificate to the estimate for one layer. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {B H : Finset (Finset α)}

local notation "dim" => Fintype.card α

/-! ## Boundaries and the profile -/

/-- Edge isoperimetry for upsets, in the form used here. -/
lemma prof_le_boundary {S : Finset α} {U : Finset (Finset α)} (hU : U ⊆ S.powerset) :
    (prof #S #U : ℝ) ≤ boundary S U := by
  have h := edge_iso S (fun t => decide (t ∈ U))
  have e : {t ∈ S.powerset | decide (t ∈ U) = true} = U := by
    ext t; simp only [mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩
  rw [e] at h
  refine h.trans_eq ?_
  rw [boundary_eq_sum, edge]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  by_cases h1 : t ∈ U <;> by_cases h2 : insert i t ∈ U <;> simp [h1, h2]

/-- A downset in the fibre cube has at most `ed` internal edges. -/
lemma edges_le_ed (S : Finset α) (D : Finset (Finset α)) (hD : D ⊆ S.powerset)
    (hdown : ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D) : ∑ Z ∈ D, #Z ≤ ed #D := by
  -- the boundary of a downset is `|S| |D| - 2 ∑ |Z|`
  have h1 := prof_le_boundary hD
  have h2 : (boundary S D : ℝ) = #S * #D - 2 * ∑ Z ∈ D, (#Z : ℝ) := by
    rw [boundary_eq_sum]
    have h3 : ∀ i ∈ S, ∑ t ∈ (S.erase i).powerset,
        (if ¬(t ∈ D ↔ insert i t ∈ D) then (1 : ℝ) else 0) = - ∑ t ∈ D, sgn i t := fun i hi => by
      have h4 : ∑ t ∈ D, sgn i t = ∑ t ∈ S.powerset, (if t ∈ D then (1 : ℝ) else 0) * sgn i t := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hD]
      rw [h4, sum_mul_sgn hi, ← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h5 : insert i t ∈ D
      · simp [h5, hdown _ h5 t (subset_insert i t)]
      · by_cases h6 : t ∈ D <;> simp [h5, h6]
    rw [sum_congr rfl h3, sum_neg_distrib, sum_comm]
    have h7 : ∀ t ∈ D, ∑ i ∈ S, sgn i t = 2 * (#t : ℝ) - #S := fun t ht => by
      have e : ∀ i, sgn i t = 2 * (if i ∈ t then (1 : ℝ) else 0) - 1 := fun i => by
        unfold sgn; split_ifs <;> norm_num
      simp only [e, sum_sub_distrib, ← mul_sum]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 (hD ht))]
      simp
    rw [sum_congr rfl h7, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  rw [h2] at h1
  unfold prof at h1; push_cast at h1
  have : (∑ Z ∈ D, (#Z : ℝ)) ≤ ed #D := by linarith
  exact_mod_cast this

lemma fibreEdges_le {X : Finset α} (hX : X ∈ B) : fibreEdges B X ≤ ed (fibreSize B X) :=
  edges_le_ed univ _ (fun _ _ => by simp) fun _ hZ _ h => fibre_down hX hZ h

/-- Lemma 5, for the links of a layer. -/
lemma link_constant {v : ℝ} (hv : v < 1 / 3) (_hv0 : 0 ≤ v)
    (h : ∀ j, v ≤ (#(link H j) : ℝ) / 2 ^ (dim - 1)) :
    LinkConstant H (2 * v / (1 - v)) := by
  intro j W hW _ hdis
  set S := (univ : Finset α).erase j with hS
  have hcS : #S = dim - 1 := by rw [hS, card_erase_of_mem (mem_univ j), card_univ]
  have h1 : #W + #(link H j) ≤ 2 ^ #S := by
    rw [← card_union_of_disjoint hdis, ← card_powerset]
    refine card_le_card (union_subset hW fun X hX => ?_)
    have := (mem_filter.1 hX).2.1
    exact mem_powerset.2 fun a ha => mem_erase.2 ⟨by rintro rfl; exact this ha, mem_univ a⟩
  have h2 : v * 2 ^ #S ≤ #(link H j) := by
    have := h j; rw [← hcS, le_div_iff₀ (by positivity)] at this; exact this
  have h1' : (#W : ℝ) + #(link H j) ≤ 2 ^ #S := by exact_mod_cast h1
  refine le_trans ?_ (prof_le_boundary hW)
  have hle : #W ≤ 2 ^ #S := by omega
  have hv1 : 0 < 1 - v := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hv1]
  rcases le_total (3 * #W) (2 * 2 ^ #S) with h3 | h3
  · have h4 := (prof_one_two #S).1 #W h3
    have h4 : (#W : ℝ) ≤ prof #S #W := by exact_mod_cast h4
    have : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    have h4 := (prof_one_two #S).2 c (by omega)
    rw [← prof_symm #S #W c hc.symm] at h4
    have h4 : 2 * (c : ℝ) ≤ prof #S #W := by exact_mod_cast h4
    have hc' : (2 : ℝ) ^ #S = #W + c := by exact_mod_cast hc
    rw [hc'] at h1' h2
    nlinarith

/-! ## The bound on one piece of the profile -/

lemma piece_bound {p : Piece} {x y : ℚ} (h : p.ok x y = true) {n U u : ℕ} {V : ℝ} (hV : 0 < V)
    (hu : 0 < u) (huV : (u : ℝ) ≤ V * 2 ^ n) (h1 : (x : ℝ) ≤ V * U / u) (h2 : V * U / u ≤ y) :
    2 * (U : ℝ) + u * p.lineR (V * U / u) / V ≤ prof n U := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  simp only [Piece.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hy, hx⟩ := h
  have hy : 3 * 2 ^ p.k * (y : ℝ) ≤ 1 := by exact_mod_cast hy
  set z : ℝ := V * U / u with hz
  have hU : (U : ℝ) = z * u / V := by rw [hz]; field_simp
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have h3 : 3 * 2 ^ p.k * z ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hy
  have h4 : 3 * 2 ^ p.k * (U : ℝ) ≤ 2 ^ n := by
    have h5 : z * u / V ≤ z * 2 ^ n := by
      rw [div_le_iff₀ hV]
      have : 0 ≤ z := by rw [hz]; positivity
      nlinarith
    have h6 : 3 * 2 ^ p.k * (z * 2 ^ n) ≤ 2 ^ n := by
      have : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
    rw [hU]
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans h6
  have h4' : 3 * 2 ^ p.k * U ≤ 2 ^ n := by exact_mod_cast h4
  unfold Piece.lineR
  split_ifs with hc
  · have hx : 1 ≤ 6 * 2 ^ p.k * (x : ℝ) := by
      have := hx.resolve_left (by simp [hc]); exact_mod_cast this
    have hx' : 1 ≤ 6 * 2 ^ p.k * z := hx.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have e : 2 * (U : ℝ) + u * (((p.k : ℝ) - 2) * z + 1 / 2 ^ (p.k + 1)) / V
        = p.k * U + u / V / 2 ^ (p.k + 1) := by rw [hU]; field_simp; ring
    rw [e]
    have hpk : (0 : ℝ) < 2 ^ p.k := by positivity
    rcases le_total (2 ^ n) (6 * 2 ^ p.k * U) with h5 | h5
    · have h6 := prof_corner p.k h5 h4'
      have h6 : (2 : ℝ) ^ (p.k + 1) * (p.k * U) + 2 ^ n ≤ 2 ^ (p.k + 1) * prof n U := by
        exact_mod_cast h6
      have h7 : (u : ℝ) / V ≤ 2 ^ n := by rw [div_le_iff₀ hV]; linarith
      have h8 : (u : ℝ) / V / 2 ^ (p.k + 1) ≤ 2 ^ n / 2 ^ (p.k + 1) :=
        div_le_div_of_nonneg_right h7 (by positivity)
      have h9 : (p.k : ℝ) * U + 2 ^ n / 2 ^ (p.k + 1) ≤ prof n U := by
        rw [← sub_nonneg]
        have : (prof n U : ℝ) - (p.k * U + 2 ^ n / 2 ^ (p.k + 1))
            = (2 ^ (p.k + 1) * prof n U - (2 ^ (p.k + 1) * (p.k * U) + 2 ^ n)) / 2 ^ (p.k + 1) := by
          field_simp
        rw [this]; exact div_nonneg (sub_nonneg.2 h6) (by positivity)
      linarith
    · have h6 := prof_low (p.k + 1) (n := n) (a := U)
        (by rw [pow_succ]; calc 3 * (2 ^ p.k * 2) * U = 6 * 2 ^ p.k * U := by ring
                                  _ ≤ 2 ^ n := h5)
      have h6 : ((p.k : ℝ) + 1 + 2) * U ≤ prof n U := by exact_mod_cast h6
      have h7 : (u : ℝ) / V / 2 ^ (p.k + 1) ≤ 3 * U := by
        rw [hU, pow_succ, div_div, div_le_iff₀ (by positivity)]
        have : 3 * (z * u / V) * (V * (2 ^ p.k * 2)) = u * (6 * 2 ^ p.k * z) := by
          field_simp; ring
        rw [this]; nlinarith
      linarith
  · have h6 := prof_low p.k h4'
    have h6 : ((p.k : ℝ) + 2) * U ≤ prof n U := by exact_mod_cast h6
    have e : 2 * (U : ℝ) + u * (p.k * z) / V = (p.k + 2) * U := by rw [hU]; field_simp; ring
    rw [e]; exact h6

/-! ## Sums of slopes -/

lemma sum_drop (l : List ℤ) : ∀ (n k : ℕ), l.length = n →
    (l.drop k).sum = ∑ j ∈ range n, if k ≤ j then l.getD j 0 else 0 := by
  induction l with
  | nil => intro n k h; simp at h; subst h; simp
  | cons a l ih =>
    intro n k h
    cases n with
    | zero => simp at h
    | succ n =>
      rw [sum_range_succ']
      cases k with
      | zero =>
        have := ih n 0 (by simpa using h)
        simp only [List.drop_zero, Nat.zero_le, ite_true] at this ⊢
        rw [List.sum_cons, this]; simp [add_comm]
      | succ k =>
        have := ih n k (by simpa using h)
        rw [List.drop_succ_cons, this]; simp

/-- The bracket in the reduction of (13), for a fibre of size `m`. -/
noncomputable def bracket (p : Params) (I : Interval) (l : Leaf) (lam : ℝ) (m : ℕ) : ℝ :=
  ((p.a : ℝ) - 2 + (1 - lam * l.hr m) * (2 * ed m / m)) / m + 2 * l.pr I.lcm m
    - (∑ j ∈ range p.J, if m ≤ j + 1 then l.sr j else 0) - ∑ j ∈ range p.J, l.ir j

/-- Shape conditions on the parameters: `n = 2^k`, and the tail `m ≥ n` decreases. -/
structure Params.Fine (p : Params) (k : ℕ) : Prop where
  n_eq : p.n = 2 ^ k
  k_le : k ≤ 6
  J_lt : p.J < p.n
  tail : 3 / 2 ≤ p.a - 2 + k

lemma quadratic_sound {I : Interval} {p : Params} {l : Leaf} {k : ℕ} (hp : p.Fine k)
    (hL : 0 < I.lcm) (hr : l.Reads I.lcm p.n) (hs : l.slope.length = p.J)
    (ht : l.intercept.length = p.J) (hq : l.entries.all (I.quadraticOk p l) = true)
    {lam : ℝ} (h0 : 0 < lam) (h1 : (I.lo : ℝ) ≤ lam) (h2 : lam ≤ I.hi) {m : ℕ} (hm : 1 ≤ m) :
    bracket p I l lam m ≤ p.u + p.c * (2 + lam) / lam := by
  have small : ∀ m, 1 ≤ m → m ≤ p.n →
      bracket p I l lam m ≤ p.u + p.c * (2 + lam) / lam := fun m hm hmn => by
    have h3 := List.all_eq_true.1 hq _ (hr.mem m hm hmn)
    unfold Interval.quadraticOk at h3
    have h4 := quad_sound h3 h1 h2
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hfuel : edFuel 8 m = ed m := edFuel_eq 8 m (by
      have := hp.n_eq; have : p.n ≤ 2 ^ 6 := this ▸ Nat.pow_le_pow_right (by norm_num) hp.k_le
      omega)
    have e1 := sum_drop l.slope p.J (m - 1) hs
    have e2 := sum_drop l.intercept p.J 0 ht
    simp only [List.drop_zero, Nat.zero_le, ite_true] at e2
    rw [hr.m_eq m hm hmn, hfuel, e1, e2] at h4
    push_cast at h4
    have cast_ite : ∀ i, (((if m - 1 ≤ i then ((l.slope.getD i 0 : ℤ) : ℚ) else 0 : ℚ)) : ℝ)
        = if m - 1 ≤ i then ((l.slope.getD i 0 : ℤ) : ℝ) else 0 := fun i => by
      split_ifs <;> simp
    simp only [cast_ite] at h4
    have e3 : (∑ j ∈ range p.J, if m ≤ j + 1 then l.sr j else 0)
        = (∑ j ∈ range p.J, if m - 1 ≤ j then ((l.slope.getD j 0 : ℤ) : ℝ) else 0) / (unit : ℤ) := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : m ≤ j + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by omega), zero_div]
    have e4 : ∑ j ∈ range p.J, l.ir j
        = (∑ j ∈ range p.J, ((l.intercept.getD j 0 : ℤ) : ℝ)) / (unit : ℤ) := by
      rw [sum_div]; rfl
    have key : 0 ≤ lam * (p.u + p.c * (2 + lam) / lam - bracket p I l lam m) := by
      refine h4.trans_eq ?_
      unfold bracket
      rw [e3, e4]
      unfold Leaf.hr Leaf.pr
      field_simp
      ring
    have := nonneg_of_mul_nonneg_right key h0
    linarith
  rcases le_or_gt m p.n with hle | hgt
  · exact small m hm hle
  · -- for large `m` compare with `m = n`
    have hn : 1 ≤ p.n := by rw [hp.n_eq]; exact Nat.one_le_two_pow
    refine le_trans ?_ (small p.n hn le_rfl)
    have hz : ∀ m, p.n ≤ m → bracket p I l lam m
        = ((p.a : ℝ) - 2 + 2 * ed m / m) / m - ∑ j ∈ range p.J, l.ir j := fun m hm => by
      unfold bracket
      rw [Leaf.hr_late hr hm, Leaf.pr_late hr hm, sum_eq_zero fun j hj => ite_eq_right (by
        have := mem_range.1 hj; have := hp.J_lt; omega)]
      ring
    rw [hz m hgt.le, hz p.n le_rfl]
    refine sub_le_sub_right ?_ _
    have g1 := ed_growth k m
    have g2 : 2 * (ed (2 ^ k) : ℤ) = k * 2 ^ k := by
      have : ∀ k : ℕ, 2 * ed (2 ^ k) = k * 2 ^ k := fun k => by
        induction k with
        | zero => simp [ed]
        | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, ed_even]; nlinarith
      exact_mod_cast this k
    have g1 : 4 * 2 ^ k * (ed m : ℝ) ≤ 2 * k * 2 ^ k * m + 3 * m * (m - 2 ^ k) := by
      exact_mod_cast g1
    have g2 : 2 * (ed (2 ^ k) : ℝ) = k * 2 ^ k := by exact_mod_cast g2
    have hN : (0 : ℝ) < 2 ^ k := by positivity
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hgt' : (2 : ℝ) ^ k ≤ m := by rw [hp.n_eq] at hgt; exact_mod_cast hgt.le
    have ha : (3 : ℝ) / 2 ≤ (p.a : ℝ) - 2 + k := by
      have := (Rat.cast_le (K := ℝ)).2 hp.tail; push_cast at this; linarith
    have g6 : (k : ℝ) * 2 ^ k / 2 ^ k = k := by field_simp
    rw [hp.n_eq]; push_cast
    rw [g2, g6, div_le_div_iff₀ hm' hN]
    have g3 : 2 * (ed m : ℝ) / m ≤ k + 3 / 2 * (m - 2 ^ k) / 2 ^ k := by
      rw [div_le_iff₀ hm', ← sub_nonneg]
      have : (k + 3 / 2 * (m - 2 ^ k) / 2 ^ k) * (m : ℝ) - 2 * ed m
          = (2 * k * 2 ^ k * m + 3 * m * (m - 2 ^ k) - 4 * 2 ^ k * ed m) / (2 * 2 ^ k) := by
        field_simp; ring
      rw [this]; exact div_nonneg (sub_nonneg.2 g1) (by positivity)
    have g4 : (k + 3 / 2 * (m - 2 ^ k) / 2 ^ k) * (2 : ℝ) ^ k = k * 2 ^ k + 3 / 2 * (m - 2 ^ k) := by
      field_simp
    have g5 := mul_le_mul_of_nonneg_right g3 hN.le
    rw [g4] at g5
    nlinarith

/-! ## The estimate from one leaf -/

lemma card_level_mono {i j : ℕ} (h : i ≤ j) : #(level B i) ≤ #(level B j) :=
  card_le_card fun _ hy => mem_level.2 ⟨(mem_level.1 hy).1, (mem_level.1 hy).2.trans h⟩

lemma card_level_le (j : ℕ) : #(level B j) ≤ #(up B) :=
  card_le_card fun _ hy => (mem_level.1 hy).1

lemma sum_level_score (hB : UnionClosed B) (j : ℕ) :
    ∑ y ∈ level B j, ∑ i, sgn i y = boundary univ (level B j) := by
  rw [boundary_up (fun _ _ => by simp) (fun t ht i _ => level_up hB ht (subset_insert i t)),
    sum_comm]

/-- The analytic core: the score is bounded below through the brackets. -/
theorem leaf_estimate (hB : UnionClosed B) (hBH : Absorbs B H) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hl : LinkConstant H lam) {p : Params} {I : Interval} {l : Leaf}
    (hL : 0 < I.lcm) (hn : p.n < 128) (hr : l.Reads I.lcm p.n)
    (hm : ∀ j < p.J, 2 * (#(level B (j + 1)) : ℝ) * (1 / (((j : ℝ) + 1) * (j + 2))
          - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2)))
        + (l.sr j * #(level B (j + 1)) + l.ir j * #(up B))
      ≤ (1 / (((j : ℝ) + 1) * (j + 2)) - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2)))
        * boundary univ (level B (j + 1)))
    (htwo : ∀ j, 2 * #(level B j) ≤ boundary univ (level B j)) :
    (p.a : ℝ) * #B - score B ≤ ∑ y ∈ up B, bracket p I l lam (size B y) := by
  have hpr := Leaf.prices hr hL hn
  set t := l.tr I.lcm with ht
  -- the unused part of the boundary
  let t' : ℕ → ℝ := fun j => 1 - t j
  have ht' : ∀ j, 1 ≤ j → 0 ≤ t' j ∧ t' j ≤ 1 := fun j hj => by
    have := hpr.t_mem j hj; simp only [t']; constructor <;> linarith
  have htail : ∀ m, 1 ≤ m → tail t' m = 1 / m - l.pr I.lcm m := fun m hm => by
    rw [← Leaf.tail_eq hr hm, ← tail_one hm, tail_eq, tail_eq, tail_eq,
      ← (tail_summable one_mem m).tsum_sub (tail_summable hpr.t_mem m)]
    refine tsum_congr fun j => ?_
    split_ifs
    · simp only [t', coef]; ring
    · simp
  -- lower bound for the unused part, level by level
  have hc : ∀ j, 0 ≤ coef t' j := coef_nonneg ht'
  have hcj : ∀ j : ℕ, coef t' (j + 1) = 1 / (((j : ℝ) + 1) * (j + 2))
      - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2)) := fun j => by
    simp only [coef, t', ht, Leaf.tr]; push_cast; field_simp; ring
  have hsum1 : Summable fun j => coef t' j * ∑ y ∈ level B j, ∑ i, sgn i y := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun j => coef t' j * boundary univ (up B))
      ((coef_summable ht').mul_right _) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 ^ dim)] with j hj
    have : level B j = up B := by
      ext y; rw [mem_level]
      exact ⟨fun h => h.1, fun h => ⟨h, (fibreSize_le _).trans hj⟩⟩
    rw [sum_level_score hB, this, Real.norm_of_nonneg (mul_nonneg (hc j) (Nat.cast_nonneg _))]
  have hsum2 : Summable fun j => coef t' j * ∑ y ∈ level B j, (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hc j) (sum_nonneg fun _ _ => by norm_num))
      (fun j => ?_) ((coef_summable ht').mul_right (2 * (#(up B) : ℝ)))
    rw [sum_const, nsmul_eq_mul, mul_comm (#(level B j) : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (card_level_le j)) (by norm_num)) (hc j)
  let ex : ℕ → ℝ := fun j => if j ∈ Icc 1 p.J then
    l.sr (j - 1) * #(level B j) + l.ir (j - 1) * #(up B) else 0
  have hexs : HasSum ex (∑ j ∈ Icc 1 p.J, ex j) := hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
  have hterm : ∀ j, coef t' j * ∑ y ∈ level B j, (2 : ℝ) + ex j
      ≤ coef t' j * ∑ y ∈ level B j, ∑ i, sgn i y := fun j => by
    rw [sum_level_score hB, sum_const, nsmul_eq_mul]
    have h2 : 2 * (#(level B j) : ℝ) ≤ boundary univ (level B j) := by exact_mod_cast htwo j
    simp only [ex]
    split_ifs with hj
    · obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have := hm i (by omega)
      rw [hcj, Nat.add_sub_cancel]
      linarith
    · rw [add_zero, mul_comm (#(level B j) : ℝ)]
      exact mul_le_mul_of_nonneg_left h2 (hc j)
  have hlow := (hsum2.add hexs.summable).tsum_le_tsum hterm hsum1
  rw [hsum2.tsum_add hexs.summable, hexs.tsum_eq, ← sum_tail ht', ← sum_tail ht'] at hlow
  -- the transfer
  have htr := transfer_core hB hBH hl hpr
  have hspread := sum_spread hB
  -- rewrite the sums over the upset through the fibre size
  have hsplit : ∑ y ∈ up B, 1 / (size B y : ℝ) * ∑ i, sgn i y
      = ∑ y ∈ up B, tail t (size B y) * ∑ i, sgn i y
        + ∑ y ∈ up B, tail t' (size B y) * ∑ i, sgn i y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hs := size_pos hB hy
    rw [htail _ hs, ← Leaf.tail_eq hr hs]; ring
  have hex : ∑ j ∈ Icc 1 p.J, ex j = ∑ y ∈ up B,
      ((∑ j ∈ range p.J, if size B y ≤ j + 1 then l.sr j else 0) + ∑ j ∈ range p.J, l.ir j) := by
    have e1 : ∑ j ∈ Icc 1 p.J, ex j
        = ∑ j ∈ range p.J, (l.sr j * #(level B (j + 1)) + l.ir j * #(up B)) := by
      refine sum_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := mem_Icc.1 hj; exact mem_range.2 (by omega)
      · intro j hj; have := mem_range.1 hj; exact mem_Icc.2 (by omega)
      · intro j hj; have := mem_Icc.1 hj; change j - 1 + 1 = j; omega
      · intro j _; exact Nat.add_sub_cancel j 1
      · intro j hj
        have h2 := mem_Icc.1 hj
        have h3 : j - 1 + 1 = j := by omega
        simp only [ex, ite_eq_left hj, h3]
    rw [e1, sum_add_distrib, sum_add_distrib, sum_comm (s := up B)]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    · rw [sum_const, nsmul_eq_mul, mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
  -- the correction term
  have hcorr : ∑ X ∈ B, (1 - lam * l.hr (fibreSize B X)) * (2 * fibreEdges B X / fibreSize B X)
      ≤ ∑ y ∈ up B, (1 - lam * l.hr (size B y)) * (2 * ed (size B y) / size B y) / size B y := by
    have e := sum_up_core hB (fun X =>
      (1 - lam * l.hr (fibreSize B X)) * (2 * ed (fibreSize B X) / fibreSize B X) / fibreSize B X)
    refine le_trans (sum_le_sum fun X hX => ?_) e.symm.le
    have hM : (0 : ℝ) < fibreSize B X := by exact_mod_cast fibreSize_pos hX
    have hh := hpr.h_mem _ (fibreSize_pos hX)
    have h2 : 0 ≤ 1 - lam * l.hr (fibreSize B X) := by nlinarith [hh.1, hh.2]
    have h3 : (fibreEdges B X : ℝ) ≤ ed (fibreSize B X) := by exact_mod_cast fibreEdges_le hX
    rw [mul_div_cancel₀ _ hM.ne']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hM.le) h2
  have hcard : (#B : ℝ) = ∑ y ∈ up B, 1 / (size B y : ℝ) := by
    have e := sum_up_core hB (fun X => 1 / (fibreSize B X : ℝ))
    refine Eq.trans ?_ e.symm
    rw [sum_congr rfl fun X hX => mul_one_div_cancel
      (by exact_mod_cast (fibreSize_pos hX).ne' : (fibreSize B X : ℝ) ≠ 0)]
    simp
  have hfin : ∑ y ∈ up B, bracket p I l lam (size B y)
      = p.a * #B + ∑ y ∈ up B, (1 - lam * l.hr (size B y)) * (2 * ed (size B y) / size B y)
            / size B y
        - ∑ y ∈ up B, tail t' (size B y) * 2
        - ∑ y ∈ up B, ((∑ j ∈ range p.J, if size B y ≤ j + 1 then l.sr j else 0)
            + ∑ j ∈ range p.J, l.ir j) := by
    rw [hcard, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [htail _ (size_pos hB hy)]
    unfold bracket
    have : (0 : ℝ) < size B y := by exact_mod_cast size_pos hB hy
    field_simp
    ring
  have e5 : ∑ X ∈ B, (1 - lam * l.hr (fibreSize B X)) * (2 * fibreEdges B X / fibreSize B X)
      = ∑ X ∈ B, 2 * (fibreEdges B X : ℝ) / fibreSize B X
        - lam * ∑ X ∈ B, l.hr (fibreSize B X) * (2 * fibreEdges B X / fibreSize B X) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun X _ => by ring
  rw [e5] at hcorr
  have e6 : ∀ y ∈ up B, ∑ _y ∈ ({y} : Finset (Finset α)), (2 : ℝ) = 2 := fun _ _ => by simp
  rw [hfin]
  rw [hex] at hlow
  linarith

end Sixteenth
