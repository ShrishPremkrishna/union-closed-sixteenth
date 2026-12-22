import Sixteenth.Layer
import Sixteenth.DataLow
import Sixteenth.DataMain
import Sixteenth.DataFourth

/-! The three statements of `Statement.lean`. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {B H : Finset (Finset α)}

local notation "dim" => Fintype.card α

lemma cover_sound {lam : ℝ} (h1 : lam < 1) : ∀ {l : List Interval} {x : ℚ}, coverOk x l = true →
    (x : ℝ) ≤ lam → ∃ I ∈ l, (I.lo : ℝ) ≤ lam ∧ lam ≤ I.hi := by
  intro l
  induction l with
  | nil =>
    intro x h hx
    simp only [coverOk, decide_eq_true_eq] at h
    subst h; push_cast at hx; linarith
  | cons I l ih =>
    intro x h hx
    simp only [coverOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total lam I.hi with h2 | h2
    · exact ⟨I, by simp, by rw [h.1]; exact hx, h2⟩
    · obtain ⟨J, hJ, h3⟩ := ih h.2 h2
      exact ⟨J, by simp [hJ], h3⟩

/-- A certificate that passes gives the estimate of its row. -/
theorem certificate_bound {p : Params} {k : ℕ} (hp : p.Fine k) (hc : 0 ≤ p.c) (hu : 0 ≤ p.u)
    {cert : List Interval} (hok : ∀ I ∈ cert, I.ok p = true) (hcov : coverOk 0 cert = true)
    (hB : UnionClosed B) (hBH : Absorbs B H) (hv : density (up B) < 1 / 3)
    (hlink : ∀ j, density (up B) ≤ (#(link H j) : ℝ) / 2 ^ (dim - 1)) :
    (p.a : ℝ) * density B - score B / 2 ^ dim ≤ p.c + p.u * density (up B) := by
  have hN : (0 : ℝ) < 2 ^ dim := by positivity
  have hc' : (0 : ℝ) ≤ p.c := by exact_mod_cast hc
  have hu' : (0 : ℝ) ≤ p.u := by exact_mod_cast hu
  rcases (up B).eq_empty_or_nonempty with he | hne
  · have hB0 : B = ∅ := subset_empty.1 (he ▸ subset_up)
    rw [he, hB0]; simp [density, score]; exact hc
  have hpos : 0 < #(up B) := card_pos.2 hne
  have hpos' : (0 : ℝ) < #(up B) := by exact_mod_cast hpos
  set v := density (up B) with hvdef
  have hv0 : 0 < v := div_pos hpos' hN
  have hvN : (#(up B) : ℝ) = v * 2 ^ dim := by rw [hvdef, density]; field_simp
  have hv1 : 0 < 1 - v := by linarith
  set lam := 2 * v / (1 - v) with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam < 1 := by rw [hlam, div_lt_one hv1]; linarith
  have hvl : v * (2 + lam) = lam := by rw [hlam]; field_simp; ring
  have hlc := link_constant (H := H) hv hv0.le hlink
  obtain ⟨I, hI, hlo, hhi⟩ := cover_sound hl1 hcov (by push_cast; exact hl0.le)
  have h := hok I hI
  simp only [Interval.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hV⟩, hVe⟩, hL⟩, hk0⟩, hk1⟩, hpc⟩, htree⟩ := h
  have hV : (0 : ℝ) < I.V := by exact_mod_cast hV
  have hVe : (I.V : ℝ) * (2 + I.hi) = I.hi := by exact_mod_cast hVe
  have hvV : v ≤ I.V := by
    by_contra hcon
    push Not at hcon
    have h2 : (0 : ℝ) < 2 + I.hi := by linarith
    have : lam * (1 - I.V) ≤ I.hi * (1 - I.V) := by nlinarith
    nlinarith
  obtain ⟨hklen, hpiece⟩ := pieces_sound hpc
  -- positions on the profile
  let z : ℕ → ℝ := fun j => I.V * #(level B (j + 1)) / #(up B)
  have hz : ∀ i j, i ≤ j → j < p.J → z i ≤ z j := fun i j hij _ => by
    have : (#(level B (i + 1)) : ℝ) ≤ #(level B (j + 1)) := by
      exact_mod_cast card_level_mono (by omega)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hV.le) hpos'.le
  have hfirst : I.knot 0 = 0 := by
    unfold Interval.knot
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hk0]; simp
  have hlast : I.knot I.pieces.length = I.V := by
    unfold Interval.knot
    rw [List.getLast?_eq_getElem?, hklen, Nat.add_sub_cancel] at hk1
    rw [List.getD_eq_getElem?_getD, hk1]; simp
  obtain ⟨b, l, hb, hsat, hleaf⟩ := tree_sound hz I.tree _ (by simp) htree (fun i hi => by
    simp only [List.getElem_replicate, hfirst, hlast]
    refine ⟨by positivity, ?_⟩
    have : (#(level B (i + 1)) : ℝ) ≤ #(up B) := by exact_mod_cast card_level_le _
    rw [div_le_iff₀ hpos']; exact mul_le_mul_of_nonneg_left this hV.le)
  simp only [Interval.leafOk, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  obtain ⟨⟨⟨⟨hprice, hs⟩, ht⟩, hmin⟩, hquad⟩ := hleaf
  have hn1 : 1 ≤ p.n := by rw [hp.n_eq]; exact Nat.one_le_two_pow
  have hn2 : p.n < 128 := by
    rw [hp.n_eq]
    calc 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hp.k_le
      _ < 128 := by norm_num
  have hr := Leaf.reads hn1 hprice
  have hprof : ∀ j, (prof dim #(level B j) : ℝ) ≤ boundary univ (level B j) := fun j => by
    have := prof_le_boundary (S := (univ : Finset α)) (U := level B j) (fun _ _ => by simp)
    rwa [card_univ] at this
  have hthird : 3 * #(up B) ≤ 2 ^ dim := by
    have : 3 * (#(up B) : ℝ) ≤ 2 ^ dim := by rw [hvN]; nlinarith
    exact_mod_cast this
  have key := leaf_estimate hB hBH hl0.le hl1.le hlc (p := p) (I := I) (l := l) hL hn2 hr
    (fun j hj => by
      have h1 := List.all_eq_true.1 hmin j (List.mem_range.2 hj)
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
      obtain ⟨⟨h2, h3⟩, h4⟩ := h1
      have hjb : j < b.length := hb ▸ hj
      rw [List.getD_eq_getElem _ _ hjb] at h2 h3 h4
      obtain ⟨h5, h6⟩ := hsat j hjb
      obtain ⟨i, hi1, hi2, hi3, hi4⟩ := knot_between (K := I.knot) h2 h5 h6
      have h7 := minorant_sound (h4 i (List.mem_range'_1.2 ⟨hi1, by omega⟩)) hi3 hi4
      have h8 := piece_bound (hpiece i (by omega)) (n := dim) (U := #(level B (j + 1)))
        (u := #(up B)) hV hpos (by rw [hvN]; exact mul_le_mul_of_nonneg_right hvV hN.le) hi3 hi4
      have h9 := h8.trans (hprof (j + 1))
      have hw : 0 ≤ 1 / (((j : ℝ) + 1) * (j + 2))
          - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2)) := by
        have h10 := (Leaf.pr_step hr hL (m := j + 1) (by omega)).2
        unfold Leaf.tr at h10; push_cast at h10
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have e : (j : ℝ) + 1 + 1 = j + 2 := by ring
        rw [e] at h10; linarith
      set w := 1 / (((j : ℝ) + 1) * (j + 2)) - (l.pr I.lcm (j + 1) - l.pr I.lcm (j + 2))
      have h11 := mul_le_mul_of_nonneg_left h9 hw
      have h12 := mul_le_mul_of_nonneg_right h7 (div_nonneg hpos'.le hV.le)
      have e1 : (l.sr j * z j + l.ir j * I.V) * (#(up B) / I.V)
          = l.sr j * #(level B (j + 1)) + l.ir j * #(up B) := by
        simp only [z]; field_simp
      rw [e1] at h12
      refine le_trans ?_ h11
      have e2 : w * (2 * (#(level B (j + 1)) : ℝ) + #(up B)
            * (I.pieces.getD i ⟨0, false⟩).lineR (I.V * #(level B (j + 1)) / #(up B)) / I.V)
          = 2 * #(level B (j + 1)) * w
            + w * (I.pieces.getD i ⟨0, false⟩).lineR (z j) * (#(up B) / I.V) := by
        simp only [z]; ring
      rw [e2]; linarith)
    (fun j => by
      have h1 := prof_two (n := dim) (a := #(level B j))
        ((Nat.mul_le_mul_left 3 (card_level_le j)).trans hthird)
      have h2 : 2 * (#(level B j) : ℝ) ≤ prof dim #(level B j) := by exact_mod_cast h1
      have := h2.trans (hprof j)
      exact_mod_cast this)
  have hsumle : ∑ y ∈ up B, bracket p I l lam (size B y)
      ≤ #(up B) * (p.u + p.c * (2 + lam) / lam) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy =>
      quadratic_sound hp hL hr hs ht hquad hl0 hlo hhi (size_pos hB hy)
  have h1 := key.trans hsumle
  have e1 : (#(up B) : ℝ) * (p.u + p.c * (2 + lam) / lam) = (p.c + p.u * v) * 2 ^ dim := by
    have : v * ((2 + lam) / lam) = 1 := by rw [← mul_div_assoc, hvl, div_self hl0.ne']
    calc _ = 2 ^ dim * (p.u * v + p.c * (v * ((2 + lam) / lam))) := by rw [hvN]; ring
      _ = _ := by rw [this]; ring
  rw [e1] at h1
  have e2 : (p.a : ℝ) * density B - score B / 2 ^ dim = (p.a * #B - score B) / 2 ^ dim := by
    unfold density; ring
  rw [e2, div_le_iff₀ hN]; exact h1

/-- The bound `s ≥ 3 b - v` of (12). -/
lemma simple_bound (hB : UnionClosed B) (hv : density (up B) < 1 / 3) :
    3 * density B - density (up B) ≤ score B / 2 ^ dim := by
  have hN : (0 : ℝ) < 2 ^ dim := by positivity
  have hthird : 3 * #(up B) ≤ 2 ^ dim := by
    unfold density at hv; rw [div_lt_iff₀ hN] at hv
    have : 3 * (#(up B) : ℝ) ≤ 2 ^ dim := by linarith
    exact_mod_cast this
  have h1 : ∑ y ∈ up B, tail (fun _ => 1) (size B y) * 2
      ≤ ∑ y ∈ up B, tail (fun _ => 1) (size B y) * ∑ i, sgn i y := by
    rw [sum_tail one_mem, sum_tail one_mem]
    have hb : ∀ j, ∑ y ∈ level B j, (2 : ℝ) ≤ ∑ y ∈ level B j, ∑ i, sgn i y := fun j => by
      rw [sum_level_score hB, sum_const, nsmul_eq_mul]
      have h1 := prof_two (n := dim) (a := #(level B j))
        ((Nat.mul_le_mul_left 3 (card_level_le j)).trans hthird)
      have h2 : 2 * (#(level B j) : ℝ) ≤ prof dim #(level B j) := by exact_mod_cast h1
      have := prof_le_boundary (S := (univ : Finset α)) (U := level B j) (fun _ _ => by simp)
      rw [card_univ] at this; linarith
    have hs : ∀ f : Finset α → ℝ, Summable fun j => coef (fun _ => 1) j * ∑ y ∈ level B j, f y :=
      fun f => by
        refine Summable.of_norm_bounded_eventually_nat
          (g := fun j => coef (fun _ => 1) j * |∑ y ∈ up B, f y|)
          ((coef_summable one_mem).mul_right _) ?_
        filter_upwards [Filter.eventually_ge_atTop (2 ^ dim)] with j hj
        have : level B j = up B := by
          ext y; rw [mem_level]
          exact ⟨fun h => h.1, fun h => ⟨h, (fibreSize_le _).trans hj⟩⟩
        rw [this, norm_mul, Real.norm_of_nonneg (coef_nonneg one_mem j), Real.norm_eq_abs]
    exact (hs _).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (hb j) (coef_nonneg one_mem j)) (hs _)
  have h2 : ∀ f : Finset α → ℝ, ∑ y ∈ up B, tail (fun _ => 1) (size B y) * f y
      = ∑ y ∈ up B, 1 / (size B y : ℝ) * f y := fun f =>
    sum_congr rfl fun y hy => by rw [tail_one (size_pos hB hy)]
  rw [h2, h2, sum_spread hB, ← sum_mul] at h1
  have hcard : ∑ y ∈ up B, 1 / (size B y : ℝ) = #B := by
    refine (sum_up_core hB (fun X => 1 / (fibreSize B X : ℝ))).trans ?_
    rw [sum_congr rfl fun X hX => mul_one_div_cancel
      (by exact_mod_cast (fibreSize_pos hX).ne' : (fibreSize B X : ℝ) ≠ 0)]
    simp
  have hup : (#(up B) : ℝ) = ∑ X ∈ B, (fibreSize B X : ℝ) := by
    have := sum_up_core hB (fun _ => 1); simpa using this
  have h3 : ∑ X ∈ B, 2 * (fibreEdges B X : ℝ) / fibreSize B X ≤ #(up B) - #B := by
    have : (#(up B) : ℝ) - #B = ∑ X ∈ B, ((fibreSize B X : ℝ) - 1) := by
      rw [sum_sub_distrib, ← hup]; simp
    rw [this]
    refine sum_le_sum fun X hX => ?_
    have hM : (0 : ℝ) < fibreSize B X := by exact_mod_cast fibreSize_pos hX
    have h4 : (fibreEdges B X : ℝ) ≤ ed (fibreSize B X) := by exact_mod_cast fibreEdges_le hX
    have h5 : 2 * (ed (fibreSize B X) : ℝ) ≤ fibreSize B X * (fibreSize B X - 1) := by
      exact_mod_cast ed_two (fibreSize B X)
    rw [div_le_iff₀ hM]; linarith
  rw [hcard] at h1
  unfold density
  rw [mul_div_assoc', ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- **Lemma 8**, the identity and the first inequality. -/
theorem redistribution : RedistributionStatement α := fun B hB => by
  refine ⟨redistribution_identity hB, ?_⟩
  have h3 := sum_eta (B := B) (fun _ => 1)
  simp only [one_mul] at h3
  rw [h3, density, div_div, mul_comm _ (2 : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hup : (#(up B) : ℝ) = ∑ X ∈ B, (fibreSize B X : ℝ) := by
    have := sum_up_core hB (fun _ => 1); simpa using this
  rw [hup, sum_div]
  refine sum_le_sum fun X hX => ?_
  have hM : (0 : ℝ) < fibreSize B X := by exact_mod_cast fibreSize_pos hX
  have h4 : (fibreEdges B X : ℝ) ≤ ed (fibreSize B X) := by exact_mod_cast fibreEdges_le hX
  have h5 : 4 * (ed (fibreSize B X) : ℝ) ≤ fibreSize B X ^ 2 := by
    exact_mod_cast ed_four (fibreSize B X)
  rw [div_le_div_iff₀ hM two_pos]; nlinarith

/-- **Proposition 9.** -/
theorem layer_estimates : LayerStatement α := fun B H hB hBH hv hlink => by
  refine ⟨?_, simple_bound hB hv, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card subset_up)) (by positivity)
  · have h := certificate_bound (p := lowParams) (k := 6)
      ⟨by decide, by decide, by decide, by norm_num [lowParams]⟩ (by norm_num [lowParams])
      (by norm_num [lowParams]) low_ok low_cover hB hBH hv hlink
    norm_num [lowParams] at h ⊢; linarith
  · have h := certificate_bound (p := mainParams) (k := 5)
      ⟨by decide, by decide, by decide, by norm_num [mainParams]⟩ (by norm_num [mainParams])
      (by norm_num [mainParams]) main_ok main_cover hB hBH hv hlink
    norm_num [mainParams] at h ⊢; linarith
  · have h := certificate_bound (p := fourthParams) (k := 3)
      ⟨by decide, by decide, by decide, by norm_num [fourthParams]⟩ (by norm_num [fourthParams])
      (by norm_num [fourthParams]) fourth_ok fourth_cover hB hBH hv hlink
    norm_num [fourthParams] at h ⊢; linarith

end Sixteenth
