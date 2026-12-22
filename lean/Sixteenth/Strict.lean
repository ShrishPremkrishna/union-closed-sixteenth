import Sixteenth.Layer

/-! The consequences of the simplest prices in Lemma 8, including the strict case. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {B H : Finset (Finset α)}

lemma two_mul_le_two_pow (d : ℕ) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · simp
    · rw [pow_succ]; omega

/-- `t = g = h = 1` is allowed. -/
lemma one_prices : Prices (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  refine ⟨one_mem, fun _ _ => zero_le_one, one_mem, fun l m hl hlm => ?_, fun l m hl hlm => ?_,
    fun d l m e _ hl he h => ?_⟩
  · exact one_div_le_one_div_of_le (by exact_mod_cast hl) (by exact_mod_cast hlm)
  · rw [tail_one hl, tail_one (by omega : 1 ≤ m), one_mul]
  · have h1 : 2 * d + 1 - e ≤ 2 ^ d + 1 - e := by have := two_mul_le_two_pow d; omega
    have h2 : (2 * d + 1 - e) * l ≤ m := (Nat.mul_le_mul_right l h1).trans h
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have : 0 < 2 ^ d + 1 - e := by have : 0 < 2 ^ d := by positivity
                                       omega
        have := Nat.mul_pos this hl; omega
      · exact h0
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h3 : ((2 * d + 1 - e : ℕ) : ℝ) * l ≤ m := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega)] at h3
    push_cast at h3
    rw [tail_one hl, tail_one hm]
    have e1 : (m : ℝ) * (1 / l - 1 / m) = m / l - 1 := by field_simp
    have h4 : 2 * (d : ℝ) + 1 - e ≤ m / l := by rw [le_div_iff₀ hl']; exact h3
    rw [e1]; linarith

lemma sum_corr_le : ∑ X ∈ B, 2 * (fibreEdges B X : ℝ) / fibreSize B X
    ≤ (∑ X ∈ B, (fibreSize B X : ℝ)) / 2 := by
  rw [sum_div]
  refine sum_le_sum fun X hX => ?_
  have hM : (0 : ℝ) < fibreSize B X := by exact_mod_cast fibreSize_pos hX
  have h4 : (fibreEdges B X : ℝ) ≤ ed (fibreSize B X) := by exact_mod_cast fibreEdges_le hX
  have h5 : 4 * (ed (fibreSize B X) : ℝ) ≤ fibreSize B X ^ 2 := by
    exact_mod_cast ed_four (fibreSize B X)
  rw [div_le_div_iff₀ hM two_pos]; nlinarith

lemma card_up (hB : UnionClosed B) : (#(up B) : ℝ) = ∑ X ∈ B, (fibreSize B X : ℝ) := by
  have := sum_up_core hB (fun _ => 1); simpa using this

lemma spread_one (hB : UnionClosed B) :
    ∑ y ∈ up B, tail (fun _ => 1) (size B y) * ∑ i, sgn i y
      = score B + ∑ X ∈ B, 2 * (fibreEdges B X : ℝ) / fibreSize B X := by
  rw [← sum_spread hB]
  exact sum_congr rfl fun y hy => by rw [tail_one (size_pos hB hy)]

/-- The lower bound for the score in Lemma 8. -/
theorem score_lower (hB : UnionClosed B) (hBH : Absorbs B H) {lam : ℝ} (h1 : lam ≤ 1)
    (hl : LinkConstant H lam) : -((1 - lam) / 2 * density (up B)) ≤ score B / 2 ^ Fintype.card α := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have h := transfer_core hB hBH hl one_prices
  rw [spread_one hB] at h
  simp only [one_mul] at h
  have h2 := sum_corr_le (B := B)
  rw [← card_up hB] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
  unfold density
  rw [le_div_iff₀ hN]
  have : -((1 - lam) / 2 * (#(up B) / 2 ^ Fintype.card α)) * 2 ^ Fintype.card α
      = -((1 - lam) * (#(up B) / 2)) := by field_simp
  rw [this]; linarith

/-- The count of residues below a minimal nonempty member `A`. -/
lemma residues_min {A : Finset α} (h0 : ∅ ∈ B) (hA : A ∈ B)
    (hmin : ∀ X ∈ B, X ⊆ A → X = ∅ ∨ X = A) :
    (2 ^ #A - 1) * fibreSize B A ≤ fibreSize B ∅ := by
  have hd : ∀ Z ∈ fibre B A, ∀ a ∈ Z, a ∉ A := fun Z hZ a ha =>
    disjoint_left.1 ((mem_fibre' hA).1 hZ).1 ha
  let F : Finset α × Finset α → Finset α := fun q => q.1 ∪ q.2
  set P := fibre B A ×ˢ A.powerset.erase A with hP
  have hF : ∀ q ∈ P, F q ∈ fibre B ∅ := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    have h4 := mem_powerset.1 h4
    refine (mem_fibre' h0).2 ⟨disjoint_empty_right _, fun X hX hs => ?_⟩
    rw [empty_union] at hs
    have h5 : X ⊆ A := ((mem_fibre' hA).1 h1).2 X hX fun a ha => by
      rcases mem_union.1 (hs ha) with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ (h4 h)
    rcases hmin X hX h5 with h | h
    · rw [h]
    · exfalso
      refine h3 (subset_antisymm h4 fun a ha => ?_)
      rcases mem_union.1 (hs (h ▸ ha)) with h6 | h6
      · exact absurd ha (hd _ h1 a h6)
      · exact h6
  have hinj : Set.InjOn F P := fun q hq r hr h => by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h1', h2'⟩ := mem_product.1 hr
    have h2 := mem_powerset.1 (mem_of_mem_erase h2)
    have h2' := mem_powerset.1 (mem_of_mem_erase h2')
    have k : ∀ a, (a ∈ q.1 ∨ a ∈ q.2) ↔ (a ∈ r.1 ∨ a ∈ r.2) := fun a => by
      simpa [F] using Finset.ext_iff.1 h a
    refine Prod.ext ?_ ?_ <;> ext a <;> have k := k a <;> have a1 := hd _ h1 a <;>
      have a2 := hd _ h1' a <;> have a3 := @h2 a <;> have a4 := @h2' a <;> tauto
  calc (2 ^ #A - 1) * fibreSize B A = #(P.image F) := by
        rw [card_image_of_injOn hinj, hP, card_product, card_erase_of_mem (mem_powerset_self A),
          card_powerset, mul_comm]; rfl
    _ ≤ fibreSize B ∅ := card_le_card fun v hv => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hv; exact hF q hq

lemma lt_two_pow_sub {k : ℕ} (hk : 3 ≤ k) : 2 * (k - 1) + 1 < 2 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The strict case of Lemma 8, as it is used in Lemma 12. -/
theorem score_pos (hB : UnionClosed B) (hBH : Absorbs B H) (hl : LinkConstant H 1) (h0 : ∅ ∈ B)
    {A : Finset α} (hA : A ∈ B) (hmin : ∀ X ∈ B, X ⊆ A → X = ∅ ∨ X = A) (h3 : 3 ≤ #A) :
    0 < score B := by
  obtain ⟨i, hi⟩ : A.Nonempty := card_pos.1 (by omega)
  have hiy : i ∉ A.erase i := notMem_erase i A
  have hA' : insert i (A.erase i) = A := insert_erase hi
  have hup : ∀ y : Finset α, y ∈ up B := fun y => mem_up.2 ⟨∅, h0, empty_subset _⟩
  have c1 : core B A = A := core_eq hA subset_rfl fun _ _ h => h
  have c0 : core B (A.erase i) = ∅ := core_eq h0 (empty_subset _) fun X hX hs => by
    rcases hmin X hX (hs.trans (erase_subset i A)) with h | h
    · rw [h]
    · exact absurd (hs (h ▸ hi)) hiy
  set l := fibreSize B A with hldef
  set m := fibreSize B ∅ with hmdef
  have s1 : size B A = l := by rw [size, c1]
  have s0 : size B (A.erase i) = m := by rw [size, c0]
  have hlpos : 0 < l := fibreSize_pos hA
  have hmpos : 0 < m := fibreSize_pos h0
  have hl' : (0 : ℝ) < l := by exact_mod_cast hlpos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hent : entering B i (A.erase i) = #A - 1 := by
    rw [entering, hA', c1, c0, insert_empty_eq, sdiff_singleton_eq_erase, card_erase_of_mem hi]
  have hg : gain B (fun _ => 1) i (core B (A.erase i)) = 0 := by
    refine ite_eq_right fun h => ?_
    have h := h.2
    rw [c0, insert_empty_eq] at h
    rcases hmin _ h (singleton_subset_iff.2 hi) with h | h
    · exact absurd h (by simp)
    · rw [← h] at h3; simp at h3
  have hls : loss B (fun _ => 1) i (core B (insert i (A.erase i))) = 0 := by
    refine ite_eq_right fun h => ?_
    have h := h.2
    rw [hA', c1] at h
    rcases hmin _ h (erase_subset i A) with h | h
    · have := card_erase_of_mem hi; rw [h, card_empty] at this; omega
    · have := card_erase_of_mem hi; rw [h] at this; omega
  set c : ℝ := 1 / l - 1 / m - 2 * ((#A - 1 : ℕ) * (1 / m)) with hc
  have hcpos : 0 < c := by
    have h4 : (2 * (#A - 1) + 1) * l < m :=
      (Nat.mul_lt_mul_of_pos_right (lt_two_pow_sub h3) hlpos).trans_le (residues_min h0 hA hmin)
    have h4 : (2 * ((#A - 1 : ℕ) : ℝ) + 1) * l < m := by exact_mod_cast h4
    have e : c = (m - (2 * ((#A - 1 : ℕ) : ℝ) + 1) * l) / (l * m) := by
      rw [hc]; field_simp; ring
    rw [e]; exact div_pos (sub_pos.2 h4) (by positivity)
  have key := transfer_slack hB hBH hl one_prices
    (fun j y => if j = i ∧ y = A.erase i then c else 0)
    (fun j y hy hj => by
      by_cases h : j = i ∧ y = A.erase i
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        rw [hent, hg, hls, hA', s1, s0, tail_one hlpos, tail_one hmpos, hc]
        linarith
      · simp only [h, ite_false, add_zero]; exact edge_ineq hB one_prices hy hj)
    (fun j y hy => absurd (hup y) hy)
  have hsum : ∑ j, ∑ y ∈ ((univ : Finset α).erase j).powerset,
      (if j = i ∧ y = A.erase i then c else 0) = c := by
    rw [sum_eq_single i, sum_eq_single (A.erase i)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (mem_powerset.2 (erase_subset_erase i (subset_univ A))) h
    · intro j _ hj; exact sum_eq_zero fun y _ => by simp [hj]
    · intro h; exact absurd (mem_univ i) h
  rw [hsum, spread_one hB] at key
  simp only [one_mul] at key
  have : (0 : ℝ) < score B := by linarith
  exact_mod_cast this

end Sixteenth
