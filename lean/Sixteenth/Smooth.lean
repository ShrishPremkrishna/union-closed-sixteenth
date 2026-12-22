import Sixteenth.Cube

/-! From upper families to arbitrary nonnegative functions supported on an upper event. -/

open Finset

namespace Sixteenth

variable {α : Type*} [DecidableEq α]

/-- Sum of positive jumps in direction `i`. -/
noncomputable def jump (S : Finset α) (f : Finset α → ℝ) (i : α) : ℝ :=
  ∑ t ∈ (S.erase i).powerset, max (f (insert i t) - f t) 0

/-- Average every inverted pair in direction `k`. -/
noncomputable def avg (k : α) (f : Finset α → ℝ) (t : Finset α) : ℝ :=
  if k ∈ t then max (f t) ((f t + f (t.erase k)) / 2)
  else min (f t) ((f t + f (insert k t)) / 2)

lemma avg_low {k : α} {t : Finset α} (h : k ∉ t) (f : Finset α → ℝ) :
    avg k f t = min (f t) ((f t + f (insert k t)) / 2) := by simp [avg, h]

lemma avg_high {k : α} {t : Finset α} (h : k ∉ t) (f : Finset α → ℝ) :
    avg k f (insert k t) = max (f (insert k t)) ((f (insert k t) + f t) / 2) := by
  simp [avg, h]

lemma four_point (a b c d : ℝ) :
    max (min b ((b + d) / 2) - min a ((a + c) / 2)) 0
      + max (max d ((d + b) / 2) - max c ((c + a) / 2)) 0 ≤ max (b - a) 0 + max (d - c) 0 := by
  rcases max_cases (b - a) 0 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
  rcases max_cases (d - c) 0 with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
  rcases min_cases b ((b + d) / 2) with ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
  rcases min_cases a ((a + c) / 2) with ⟨e4, h4⟩ | ⟨e4, h4⟩ <;>
  rcases max_cases d ((d + b) / 2) with ⟨e5, h5⟩ | ⟨e5, h5⟩ <;>
  rcases max_cases c ((c + a) / 2) with ⟨e6, h6⟩ | ⟨e6, h6⟩ <;>
  rw [e1, e2, e3, e4, e5, e6] <;>
  first
  | (exfalso; linarith)
  | (rw [← max_add_add_right]; refine max_le ?_ ?_ <;> rw [add_comm, ← max_add_add_right] <;>
      refine max_le ?_ ?_ <;> linarith)

lemma sum_avg {S : Finset α} {k : α} (hk : k ∈ S) (f : Finset α → ℝ) :
    ∑ t ∈ S.powerset, avg k f t = ∑ t ∈ S.powerset, f t := by
  rw [sum_split hk, sum_split hk]
  refine sum_congr rfl fun t ht => ?_
  have h : k ∉ t := fun h => notMem_erase k S (mem_powerset.1 ht h)
  rw [avg_low h, avg_high h]
  rcases le_total (f t) (f (insert k t)) with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma jump_avg {S : Finset α} {k i : α} (hk : k ∈ S) (f : Finset α → ℝ) :
    jump S (avg k f) i ≤ jump S f i := by
  unfold jump
  by_cases hik : i = k
  · subst hik
    refine sum_le_sum fun t ht => ?_
    have h : i ∉ t := fun h => notMem_erase i S (mem_powerset.1 ht h)
    rw [avg_low h, avg_high h]
    refine max_le ?_ (le_max_right _ _)
    rcases le_total (f t) (f (insert i t)) with h1 | h1
    · have e1 := min_eq_left (show f t ≤ (f t + f (insert i t)) / 2 by linarith)
      have e2 := max_eq_left (show (f (insert i t) + f t) / 2 ≤ f (insert i t) by linarith)
      rw [e1, e2]; exact le_max_left _ _
    · have e1 := min_eq_right (show (f t + f (insert i t)) / 2 ≤ f t by linarith)
      have e2 := max_eq_right (show f (insert i t) ≤ (f (insert i t) + f t) / 2 by linarith)
      rw [e1, e2]; exact le_max_of_le_right (by linarith)
  · have hk' : k ∈ S.erase i := mem_erase.2 ⟨fun h => hik h.symm, hk⟩
    rw [sum_split hk', sum_split hk' (fun t => max (f (insert i t) - f t) 0)]
    refine sum_le_sum fun t ht => ?_
    have h : k ∉ t := fun h => notMem_erase k _ (mem_powerset.1 ht h)
    have h' : k ∉ insert i t := by simp [h, Ne.symm hik]
    rw [avg_low h, avg_high h, Finset.insert_comm i k t, avg_low h', avg_high h']
    exact four_point _ _ _ _

/-- After one pass over the coordinates the function increases. -/
lemma smooth {S : Finset α} {E : Finset α → Prop}
    (hE : ∀ t, ∀ i, E t → E (insert i t)) (f : Finset α → ℝ)
    (h0 : ∀ t, 0 ≤ f t) (hs : ∀ t, f t ≠ 0 → E t) (K : Finset α) (hK : K ⊆ S) :
    ∃ g : Finset α → ℝ, (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≠ 0 → E t) ∧
      ∑ t ∈ S.powerset, g t = ∑ t ∈ S.powerset, f t ∧ (∀ i, jump S g i ≤ jump S f i) ∧
      ∀ k ∈ K, ∀ t, g t ≤ g (insert k t) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨f, h0, hs, rfl, fun _ => le_rfl, by simp⟩
  | insert k K hk ih =>
    obtain ⟨g, g0, gs, gsum, gj, gm⟩ := ih ((subset_insert k K).trans hK)
    have hkS : k ∈ S := hK (mem_insert_self k K)
    refine ⟨avg k g, ?_, ?_, (sum_avg hkS g).trans gsum,
      fun i => (jump_avg hkS g).trans (gj i), ?_⟩
    · intro t; unfold avg; split_ifs
      · exact (g0 t).trans (le_max_left _ _)
      · exact le_min (g0 t) (by linarith [g0 t, g0 (insert k t)])
    · intro t ht
      by_cases hkt : k ∈ t
      · by_cases h1 : g t = 0
        · have h2 : g (t.erase k) ≠ 0 := fun h2 => ht (by simp [avg, hkt, h1, h2])
          have := hE _ k (gs _ h2)
          rwa [insert_erase hkt] at this
        · exact gs t h1
      · refine gs t fun h1 => ht ?_
        have h2 := g0 (insert k t)
        rw [avg_low hkt, h1, zero_add]
        exact min_eq_left (by positivity)
    · intro i hi t
      by_cases hik : i = k
      · subst hik
        by_cases hit : i ∈ t
        · rw [insert_eq_self.2 hit]
        · rw [avg_low hit, avg_high hit]
          rcases le_total (g t) (g (insert i t)) with h | h
          · exact (min_le_left _ _).trans (h.trans (le_max_left _ _))
          · exact (min_le_right _ _).trans (by rw [add_comm]; exact le_max_right _ _)
      · have hi' : i ∈ K := (mem_insert.1 hi).resolve_left hik
        have m := gm i hi'
        by_cases hkt : k ∈ t
        · have e1 : avg k g t = max (g t) ((g t + g (t.erase k)) / 2) := by simp [avg, hkt]
          have e2 : avg k g (insert i t)
              = max (g (insert i t)) ((g (insert i t) + g (insert i (t.erase k))) / 2) := by
            simp [avg, hkt, erase_insert_of_ne hik]
          rw [e1, e2]
          exact max_le_max (m t) (by linarith [m t, m (t.erase k)])
        · have hkt' : k ∉ insert i t := by simp [hkt, Ne.symm hik]
          rw [avg_low hkt, avg_low hkt', ← Finset.insert_comm i k t]
          exact min_le_min (m t) (by linarith [m t, m (insert k t)])

/-- An increasing function is a positive combination of upper families. -/
lemma layer {S : Finset α} {E : Finset α → Prop} (φ : Finset α → ℝ)
    (H : ∀ B : Finset (Finset α), B ⊆ S.powerset → (∀ t ∈ B, ∀ i ∈ S, insert i t ∈ B) →
      (∀ t ∈ B, E t) → 0 ≤ ∑ t ∈ B, φ t)
    (g : Finset α → ℝ) (g0 : ∀ t, 0 ≤ g t) (gs : ∀ t, g t ≠ 0 → E t)
    (gm : ∀ k ∈ S, ∀ t ∈ S.powerset, g t ≤ g (insert k t)) :
    0 ≤ ∑ t ∈ S.powerset, g t * φ t := by
  classical
  induction h : #{t ∈ S.powerset | g t ≠ 0} using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    set B := {t ∈ S.powerset | g t ≠ 0} with hB
    rcases B.eq_empty_or_nonempty with he | hne
    · refine (sum_eq_zero fun t ht => ?_).ge
      by_contra hc
      have : t ∈ B := mem_filter.2 ⟨ht, fun h0 => hc (by rw [h0, zero_mul])⟩
      rw [he] at this; exact absurd this (notMem_empty t)
    obtain ⟨u, hu, hmin⟩ := exists_min_image B g hne
    have hupos : 0 < g u := lt_of_le_of_ne (g0 u) (Ne.symm (mem_filter.1 hu).2)
    have hup : ∀ t ∈ B, ∀ i ∈ S, insert i t ∈ B := fun t ht i hi => by
      have h1 := mem_filter.1 ht
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hi (mem_powerset.1 h1.1)), ?_⟩
      have h2 : 0 < g t := lt_of_le_of_ne (g0 t) (Ne.symm h1.2)
      exact (h2.trans_le (gm i hi t h1.1)).ne'
    -- subtract the smallest positive value on the support
    let g' : Finset α → ℝ := fun t => if t ∈ B then g t - g u else 0
    have hBS : B ⊆ S.powerset := filter_subset _ _
    have key : ∑ t ∈ S.powerset, g t * φ t
        = ∑ t ∈ S.powerset, g' t * φ t + g u * ∑ t ∈ B, φ t := by
      rw [hB, sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      simp only [g']
      by_cases h0 : g t = 0
      · have : t ∉ B := fun h => (mem_filter.1 h).2 h0
        simp [h0, this]
      · have : t ∈ B := mem_filter.2 ⟨ht, h0⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true h0)]; ring
    rw [key]
    refine add_nonneg ?_ (mul_nonneg hupos.le
      (H B hBS hup fun t ht => gs t (mem_filter.1 ht).2))
    refine ih #{t ∈ S.powerset | g' t ≠ 0} ?_ g' ?_ ?_ ?_ rfl
    · rw [← h]
      refine card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
      · have h1 := mem_filter.1 ht
        by_contra hc
        exact h1.2 (by simp [g', hc])
      · have := (mem_filter.1 (hsub hu)).2
        simp [g'] at this
    · intro t; simp only [g']; split_ifs with h1
      · exact sub_nonneg.2 (hmin t h1)
      · exact le_rfl
    · intro t ht
      have h1 : t ∈ B := by by_contra hc; exact ht (by simp [g', hc])
      exact gs t (mem_filter.1 h1).2
    · intro k hk t ht
      simp only [g']
      by_cases h1 : t ∈ B
      · simp only [h1, hup t h1 k hk, ite_true]; linarith [gm k hk t ht]
      · simp only [h1, ite_false]; split_ifs with h2
        · exact sub_nonneg.2 (hmin _ h2)
        · exact le_rfl

/-- Tests on upper families bound positive jumps of any nonnegative function on an upper event. -/
theorem smooth_bound {S : Finset α} {E : Finset α → Prop} (hE : ∀ t, ∀ i, E t → E (insert i t))
    (c : α → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i) (b : ℝ)
    (H : ∀ B : Finset (Finset α), B ⊆ S.powerset → (∀ t ∈ B, ∀ i ∈ S, insert i t ∈ B) →
      (∀ t ∈ B, E t) → b * #B ≤ ∑ i ∈ S, c i * ∑ t ∈ B, sgn i t)
    (f : Finset α → ℝ) (h0 : ∀ t, 0 ≤ f t) (hs : ∀ t, f t ≠ 0 → E t) :
    b * ∑ t ∈ S.powerset, f t ≤ ∑ i ∈ S, c i * jump S f i := by
  obtain ⟨g, g0, gs, gsum, gj, gm⟩ := smooth hE f h0 hs S subset_rfl
  have h1 := layer (S := S) (E := E) (fun t => ∑ i ∈ S, c i * sgn i t - b)
    (fun B hB hu hBE => by
      have := H B hB hu hBE
      rw [sum_sub_distrib, sum_comm]
      simp only [← mul_sum, sum_const, nsmul_eq_mul]; linarith)
    g g0 gs (fun k hk t _ => gm k hk t)
  have h2 : ∑ t ∈ S.powerset, g t * (∑ i ∈ S, c i * sgn i t - b)
      = ∑ i ∈ S, c i * jump S g i - b * ∑ t ∈ S.powerset, g t := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have h3 : jump S g i = ∑ t ∈ S.powerset, g t * sgn i t := by
        rw [sum_mul_sgn hi]
        exact sum_congr rfl fun t _ => max_eq_left (sub_nonneg.2 (gm i hi t))
      rw [h3, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    · exact sum_congr rfl fun t _ => by ring
  rw [h2, gsum] at h1
  have h3 : ∑ i ∈ S, c i * jump S g i ≤ ∑ i ∈ S, c i * jump S f i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (gj i) (hc i hi)
  linarith

end Sixteenth
