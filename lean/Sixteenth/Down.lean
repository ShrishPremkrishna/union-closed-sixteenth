import Sixteenth.Core
import Sixteenth.Smooth

/-! Boundaries of upsets, and Lemma 6 (smoothing) in the orientation of the paper. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α]

lemma sum_compl_powerset (S : Finset α) (F : Finset α → ℝ) :
    ∑ t ∈ S.powerset, F (S \ t) = ∑ t ∈ S.powerset, F t := by
  refine sum_nbij' (fun t => S \ t) (fun t => S \ t) ?_ ?_ ?_ ?_ ?_ <;> intro t ht
  · exact mem_powerset.2 sdiff_subset
  · exact mem_powerset.2 sdiff_subset
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 ht)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 ht)
  · rfl

lemma boundary_eq_sum (S : Finset α) (W : Finset (Finset α)) :
    (boundary S W : ℝ) = ∑ i ∈ S, ∑ t ∈ (S.erase i).powerset,
      if ¬(t ∈ W ↔ insert i t ∈ W) then (1 : ℝ) else 0 := by
  unfold boundary; push_cast
  exact sum_congr rfl fun i _ => by rw [sum_boole]

/-- Equation (1): the boundary of an upset is its score. -/
lemma boundary_up {S : Finset α} {U : Finset (Finset α)} (hU : U ⊆ S.powerset)
    (h : ∀ t ∈ U, ∀ i ∈ S, insert i t ∈ U) :
    (boundary S U : ℝ) = ∑ i ∈ S, ∑ t ∈ U, sgn i t := by
  rw [boundary_eq_sum]
  refine sum_congr rfl fun i hi => ?_
  have h1 : ∑ t ∈ U, sgn i t = ∑ t ∈ S.powerset, (if t ∈ U then (1 : ℝ) else 0) * sgn i t := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hU]
  rw [h1, sum_mul_sgn hi]
  refine sum_congr rfl fun t _ => ?_
  by_cases h2 : t ∈ U
  · simp [h2, h t h2 i hi]
  · by_cases h3 : insert i t ∈ U <;> simp [h2, h3]

lemma up_of_insert {S : Finset α} {U : Finset (Finset α)}
    (h : ∀ t ∈ U, ∀ i ∈ S, insert i t ∈ U) {t u : Finset α} (ht : t ∈ U) (htu : t ⊆ u)
    (hu : u ⊆ S) : u ∈ U := by
  have key : ∀ D : Finset α, D ⊆ S → t ∪ D ∈ U := fun D => by
    induction D using Finset.induction_on with
    | empty => intro _; simpa using ht
    | insert a D _ ih =>
      intro hD
      rw [union_insert]
      exact h _ (ih ((subset_insert a D).trans hD)) a (hD (mem_insert_self a D))
  have := key u hu
  rwa [union_eq_right.2 htu] at this

/-- **Lemma 6.** -/
theorem smooth_down (S : Finset α) (G : Finset α → Prop)
    (hG : ∀ s t, s ⊆ t → t ⊆ S → G s → G t) (lam : ℝ)
    (H : ∀ W ⊆ S.powerset, (∀ X ∈ W, ∀ Y ⊆ X, Y ∈ W) → (∀ X ∈ W, ¬G X) →
      lam * #W ≤ boundary S W)
    (w : Finset α → ℝ) (w0 : ∀ t, 0 ≤ w t) (ws : ∀ t, t ⊆ S → G t → w t = 0) :
    lam * ∑ t ∈ S.powerset, w t ≤
      ∑ i ∈ S, ∑ t ∈ (S.erase i).powerset, max (w t - w (insert i t)) 0 := by
  have key := smooth_bound (S := S) (E := fun t => ¬G (S \ t))
    (fun t i ht h => ht (hG _ _ (sdiff_subset_sdiff subset_rfl (subset_insert i t)) sdiff_subset h))
    (fun _ => 1) (fun _ _ => zero_le_one) lam ?_ (fun t => w (S \ t)) (fun t => w0 _)
    (fun t ht h => ht (ws _ sdiff_subset h))
  · rw [sum_compl_powerset S w] at key
    refine key.trans_eq (sum_congr rfl fun i hi => ?_)
    rw [one_mul, jump, ← sum_compl_powerset (S.erase i)]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_powerset.1 ht
    have hit : i ∉ t := fun h => notMem_erase i S (ht h)
    have e1 : S \ insert i (S.erase i \ t) = t := by
      ext a; have := @ht a
      simp only [mem_sdiff, mem_insert, mem_erase] at this ⊢
      by_cases hai : a = i
      · subst hai; simp [hit]
      · tauto
    have e2 : S \ (S.erase i \ t) = insert i t := by
      ext a; have := @ht a
      simp only [mem_sdiff, mem_insert, mem_erase] at this ⊢
      by_cases hai : a = i
      · subst hai; simp [hi]
      · tauto
    simp only [e1, e2]
  · intro U hU hup hUG
    have hinj : Set.InjOn (fun t => S \ t) (U : Set (Finset α)) := fun s hs t ht h => by
      have hs := mem_powerset.1 (hU hs)
      have ht := mem_powerset.1 (hU ht)
      have h : S \ s = S \ t := h
      rw [← Finset.sdiff_sdiff_eq_self hs, h, Finset.sdiff_sdiff_eq_self ht]
    set W := U.image (fun t => S \ t) with hW
    have hWm : ∀ t, t ⊆ S → (S \ t ∈ W ↔ t ∈ U) := fun t ht => by
      refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
      obtain ⟨s, hs, hst⟩ := mem_image.1 h
      have hsS := mem_powerset.1 (hU hs)
      rw [← Finset.sdiff_sdiff_eq_self ht, ← hst, Finset.sdiff_sdiff_eq_self hsS]; exact hs
    have h1 := H W (fun X hX => by
        obtain ⟨s, _, rfl⟩ := mem_image.1 hX; exact mem_powerset.2 sdiff_subset)
      (fun X hX Y hY => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hX
        have hYS : Y ⊆ S := hY.trans sdiff_subset
        have : S \ Y ∈ U := up_of_insert hup hs (fun a ha => mem_sdiff.2
          ⟨mem_powerset.1 (hU hs) ha, fun h => (mem_sdiff.1 (hY h)).2 ha⟩) sdiff_subset
        rw [← Finset.sdiff_sdiff_eq_self hYS]; exact mem_image_of_mem _ this)
      (fun X hX => by obtain ⟨s, hs, rfl⟩ := mem_image.1 hX; exact hUG s hs)
    rw [card_image_of_injOn hinj] at h1
    refine h1.trans_eq ?_
    simp only [one_mul]
    rw [← boundary_up hU hup, boundary_eq_sum, boundary_eq_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_compl_powerset (S.erase i)]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_powerset.1 ht
    have hit : i ∉ t := fun h => notMem_erase i S (ht h)
    have htS : t ⊆ S := ht.trans (erase_subset i S)
    have e1 : S.erase i \ t = S \ insert i t := by
      ext a; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have e2 : insert i (S.erase i \ t) = S \ t := by
      ext a; simp only [mem_sdiff, mem_insert, mem_erase]
      by_cases hai : a = i
      · subst hai; simp [hi, hit]
      · tauto
    have h5 := hWm t htS
    have h6 := hWm _ (insert_subset hi htS)
    rw [e2, e1]
    by_cases h7 : t ∈ U <;> by_cases h8 : insert i t ∈ U <;> simp [h5, h6, h7, h8]

end Sixteenth
