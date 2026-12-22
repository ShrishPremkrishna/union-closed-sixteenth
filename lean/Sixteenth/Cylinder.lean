import Sixteenth.Strict

/-!
# Restricted families on the whole cube

For a set `S` of points and `C` outside `S`, the paper considers `{A ∩ S : A ∈ F, A \ S = C}` as a
family on `S`. Here it is extended freely over the points outside `S`, so that all families live on
the same cube. Densities, normalized scores and measures of links do not change.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

/-- `{A : (A ∩ S) ∪ C ∈ F}`. -/
def cyl (F : Finset (Finset α)) (S C : Finset α) : Finset (Finset α) := {A | (A ∩ S) ∪ C ∈ F}

lemma mem_cyl {S C A : Finset α} : A ∈ cyl F S C ↔ (A ∩ S) ∪ C ∈ F := by simp [cyl]

lemma mem_cyl_empty {S A : Finset α} : A ∈ cyl F S ∅ ↔ A ∩ S ∈ F := by simp [cyl]

lemma cyl_union {S C D : Finset α} (hF : UnionClosed F) {A A' : Finset α} (hA : A ∈ cyl F S C)
    (hA' : A' ∈ cyl F S D) : A ∪ A' ∈ cyl F S (C ∪ D) := by
  rw [mem_cyl] at hA hA' ⊢
  have : (A ∪ A') ∩ S ∪ (C ∪ D) = ((A ∩ S) ∪ C) ∪ ((A' ∩ S) ∪ D) := by
    ext a; simp only [mem_union, mem_inter]; tauto
  rw [this]; exact hF _ hA _ hA'

lemma cyl_unionClosed (hF : UnionClosed F) (S C : Finset α) : UnionClosed (cyl F S C) :=
  fun A hA A' hA' => by have := cyl_union hF hA hA'; rwa [union_self] at this

lemma cyl_absorbs (hF : UnionClosed F) (S C : Finset α) : Absorbs (cyl F S C) (cyl F S ∅) :=
  fun A hA A' hA' => by have := cyl_union hF hA hA'; rwa [union_empty] at this

/-- Points outside `S` are free. -/
lemma insert_mem_cyl {S C A : Finset α} {q : α} (hq : q ∉ S) :
    insert q A ∈ cyl F S C ↔ A ∈ cyl F S C := by
  rw [mem_cyl, mem_cyl, insert_inter_of_notMem hq]

/-! ## Sums over the cube -/

/-- Split the cube over a set `R` and its complement. -/
lemma sum_split_set {M : Type*} [AddCommMonoid M] (R : Finset α) (g : Finset α → M) :
    ∑ A, g A = ∑ D ∈ (univ \ R).powerset, ∑ C ∈ R.powerset, g (D ∪ C) := by
  rw [← sum_product']
  refine sum_nbij' (fun A => (A \ R, A ∩ R)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro A _
    exact mem_product.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (subset_univ A) subset_rfl),
      mem_powerset.2 inter_subset_right⟩
  · intro p _; exact mem_univ _
  · intro A _; exact sdiff_union_inter A R
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h1 := mem_powerset.1 h1
    have h2 := mem_powerset.1 h2
    refine Prod.ext ?_ ?_ <;> ext a <;> have a1 := @h1 a <;> have a2 := @h2 a <;>
      simp only [mem_sdiff, mem_union, mem_inter, mem_univ, true_and] at a1 a2 ⊢ <;> tauto
  · intro A _; exact congrArg g (sdiff_union_inter A R).symm

/-- Averaging over the points of `R` before and after fixing them. -/
lemma sum_slices (R : Finset α) (g : Finset α → ℝ) :
    ∑ C ∈ R.powerset, ∑ A, g (A \ R ∪ C) = 2 ^ #R * ∑ A, g A := by
  have h1 : ∀ C ∈ R.powerset, ∑ A, g (A \ R ∪ C) = 2 ^ #R * ∑ D ∈ (univ \ R).powerset, g (D ∪ C) :=
    fun C _ => by
      rw [sum_split_set R, mul_sum]
      refine sum_congr rfl fun D hD => ?_
      have h2 : ∀ C' ∈ R.powerset, g ((D ∪ C') \ R ∪ C) = g (D ∪ C) := fun C' hC' => by
        congr 2
        have h3 := mem_powerset.1 hD
        have h4 := mem_powerset.1 hC'
        ext a; have a1 := @h3 a; have a2 := @h4 a
        simp only [mem_sdiff, mem_union, mem_univ, true_and] at a1 a2 ⊢; tauto
      rw [sum_congr rfl h2, sum_const, card_powerset, nsmul_eq_mul]; push_cast; rfl
  rw [sum_congr rfl h1, ← mul_sum, sum_comm, sum_split_set R]

lemma score_sum (G : Finset (Finset α)) :
    (score G : ℝ) = ∑ i, ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn i A := by
  rw [score_eq, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, one_mul, zero_mul]; simp

/-- A free point has balanced column. -/
lemma sum_free {G : Finset (Finset α)} {q : α} (h : ∀ A, insert q A ∈ G ↔ A ∈ G) :
    ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn q A = 0 := by
  have := sum_mul_sgn (mem_univ q) (fun A => if A ∈ G then (1 : ℝ) else 0)
  rw [powerset_univ] at this
  rw [this]
  exact sum_eq_zero fun t _ => by simp [h]

/-! ## Removing one point -/

lemma card_real (G : Finset (Finset α)) : (#G : ℝ) = ∑ A, if A ∈ G then (1 : ℝ) else 0 := by simp

lemma sum_sgn_insert {q : α} {t : Finset α} (hq : q ∉ t) :
    ∑ i, sgn i (insert q t) = ∑ i, sgn i t + 2 := by
  rw [sum_sgn, sum_sgn, card_insert_of_notMem hq]; push_cast; ring

section
variable {S : Finset α} {q : α}

lemma cyl_low (_hq : q ∉ S) {t : Finset α} (ht : q ∉ t) :
    t ∈ cyl F (insert q S) ∅ ↔ t ∈ cyl F S ∅ := by
  rw [mem_cyl_empty, mem_cyl_empty, inter_insert_of_notMem ht]

lemma cyl_high {t : Finset α} (_ht : q ∉ t) :
    insert q t ∈ cyl F (insert q S) ∅ ↔ t ∈ cyl F S {q} := by
  rw [mem_cyl_empty, mem_cyl, ← insert_inter_distrib, union_singleton]

lemma density_rec (hq : q ∉ S) :
    density (cyl F (insert q S) ∅) = (density (cyl F S ∅) + density (cyl F S {q})) / 2 := by
  have h1 : (#(cyl F (insert q S) ∅) : ℝ) = (#(cyl F S ∅) + #(cyl F S {q})) / 2 := by
    rw [card_real, card_real (cyl F S ∅), card_real (cyl F S {q}), sum_univ_split q,
      sum_univ_split q, sum_univ_split q, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun t ht => ?_
    have ht := notMem_low ht
    simp only [cyl_low hq ht, cyl_high ht, insert_mem_cyl hq]
    ring
  unfold density; rw [h1]; ring

/-- Normalized score. -/
noncomputable def nscore (G : Finset (Finset α)) : ℝ := (score G : ℝ) / 2 ^ Fintype.card α

lemma nscore_rec (hq : q ∉ S) :
    nscore (cyl F (insert q S) ∅) = (nscore (cyl F S ∅) + nscore (cyl F S {q})
      + density (cyl F S {q}) - density (cyl F S ∅)) / 2 := by
  have e : ∀ G : Finset (Finset α), (score G : ℝ)
      = ∑ t ∈ (univ.erase q).powerset, ((if t ∈ G then (1 : ℝ) else 0) * ∑ i, sgn i t
        + (if insert q t ∈ G then (1 : ℝ) else 0) * (∑ i, sgn i t + 2)) := fun G => by
    have : (score G : ℝ) = ∑ A, (if A ∈ G then (1 : ℝ) else 0) * ∑ i, sgn i A := by
      rw [score_eq]; simp
    rw [this, sum_univ_split q]
    exact sum_congr rfl fun t ht => by rw [sum_sgn_insert (notMem_low ht)]
  have h1 : (score (cyl F (insert q S) ∅) : ℝ) = (score (cyl F S ∅) + score (cyl F S {q})
      + #(cyl F S {q}) - #(cyl F S ∅)) / 2 := by
    rw [e, e (cyl F S ∅), e (cyl F S {q}), card_real (cyl F S {q}), card_real (cyl F S ∅),
      sum_univ_split q (fun A => if A ∈ cyl F S {q} then (1 : ℝ) else 0),
      sum_univ_split q (fun A => if A ∈ cyl F S ∅ then (1 : ℝ) else 0),
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun t ht => ?_
    have ht := notMem_low ht
    simp only [cyl_low hq ht, cyl_high ht, insert_mem_cyl hq]
    ring
  unfold nscore density; rw [h1]; ring

lemma up_free (hq : q ∉ S) {C A : Finset α} : insert q A ∈ up (cyl F S C) ↔ A ∈ up (cyl F S C) := by
  refine ⟨fun h => ?_, fun h => up_mono h (subset_insert q A)⟩
  obtain ⟨Y, hY, hs⟩ := mem_up.1 h
  refine mem_up.2 ⟨Y.erase q, ?_, fun a ha => ?_⟩
  · by_cases hqY : q ∈ Y
    · rw [← insert_mem_cyl hq, insert_erase hqY]; exact hY
    · rwa [erase_eq_of_notMem hqY]
  · obtain ⟨h1, h2⟩ := mem_erase.1 ha
    exact (mem_insert.1 (hs h2)).resolve_left h1

/-- The upward link of `q` is the upset generated by the layer of `q`. -/
lemma mem_link_iff (hq : q ∉ S) {t : Finset α} (ht : q ∉ t) :
    t ∈ link (cyl F (insert q S) ∅) q ↔ t ∈ up (cyl F S {q}) := by
  simp only [link, mem_filter, mem_univ, true_and, ht, not_false_eq_true]
  constructor
  · rintro ⟨Y, hY, hqY, hs⟩
    rw [← up_free hq]
    refine mem_up.2 ⟨Y, ?_, hs⟩
    rw [← insert_erase hqY, cyl_high (notMem_erase q Y)] at hY
    rw [← insert_erase hqY, insert_mem_cyl hq]; exact hY
  · intro h
    obtain ⟨Y, hY, hs⟩ := mem_up.1 h
    have : q ∉ Y := fun h => ht (hs h)
    exact ⟨insert q Y, (cyl_high this).2 hY, mem_insert_self q Y, insert_subset_insert q hs⟩

/-- Measure of an upward link in its own cube. -/
noncomputable def linkMeasure (G : Finset (Finset α)) (x : α) : ℝ :=
  (#(link G x) : ℝ) / 2 ^ (Fintype.card α - 1)

lemma two_pow_card (x : α) : (2 : ℝ) ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
  have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
  rw [← pow_succ']; congr 1; omega

lemma linkMeasure_layer (hq : q ∉ S) :
    linkMeasure (cyl F (insert q S) ∅) q = density (up (cyl F S {q})) := by
  have h1 : (#(up (cyl F S {q})) : ℝ) = 2 * #(link (cyl F (insert q S) ∅) q) := by
    rw [card_real, card_real (link _ q), sum_univ_split q, sum_univ_split q, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht := notMem_low ht
    have h2 : insert q t ∉ link (cyl F (insert q S) ∅) q := fun h =>
      (mem_filter.1 h).2.1 (mem_insert_self q t)
    simp only [up_free hq, mem_link_iff hq ht, h2, ite_false]; ring
  unfold linkMeasure density
  rw [h1, two_pow_card q]
  have : (2 : ℝ) ^ (Fintype.card α - 1) ≠ 0 := by positivity
  field_simp

end

lemma linkMeasure_mono {G G' : Finset (Finset α)} (h : G ⊆ G') (x : α) :
    linkMeasure G x ≤ linkMeasure G' x := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (by positivity)
  obtain ⟨_, h1, Y, hY, h2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨mem_univ _, h1, Y, h hY, h2⟩

/-- If `{x}` is a member, the upward link is everything. -/
lemma linkMeasure_single {G : Finset (Finset α)} {x : α} (h : {x} ∈ G) : linkMeasure G x = 1 := by
  have : link G x = (univ.erase x).powerset := by
    ext X
    simp only [link, mem_filter, mem_univ, true_and, mem_powerset, subset_erase, subset_univ]
    exact ⟨fun h => h.1, fun h1 => ⟨h1, {x}, h, mem_singleton_self x, by simp⟩⟩
  unfold linkMeasure
  rw [this, card_powerset, card_erase_of_mem (mem_univ x), card_univ]
  push_cast; exact div_self (by positivity)

/-- If `{x, y}` is a member, the upward link of `x` has measure at least one half. -/
lemma linkMeasure_pair {G : Finset (Finset α)} {x y : α} (hxy : x ≠ y) (h : {x, y} ∈ G) :
    1 / 2 ≤ linkMeasure G x := by
  have h1 : ((univ.erase x).erase y).powerset.image (insert y) ⊆ link G x := fun X hX => by
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hX
    have hZ := mem_powerset.1 hZ
    refine mem_filter.2 ⟨mem_univ _, fun h2 => ?_, {x, y}, h, by simp, ?_⟩
    · rcases mem_insert.1 h2 with h3 | h3
      · exact hxy h3
      · exact notMem_erase x univ (mem_of_mem_erase (hZ h3))
    · intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto
  have h2 : #(((univ.erase x).erase y).powerset.image (insert y)) = 2 ^ (Fintype.card α - 2) := by
    rw [card_image_of_injOn, card_powerset, card_erase_of_mem (by simp [hxy.symm]),
      card_erase_of_mem (mem_univ x), card_univ]; · rfl
    intro Z hZ Z' hZ' he
    have a1 : y ∉ Z := fun h => notMem_erase y _ (mem_powerset.1 hZ h)
    have a2 : y ∉ Z' := fun h => notMem_erase y _ (mem_powerset.1 hZ' h)
    rw [← erase_insert a1, ← erase_insert a2]; exact congrArg (fun s => s.erase y) he
  have h3 := card_le_card h1
  rw [h2] at h3
  have h3 : (2 : ℝ) ^ (Fintype.card α - 2) ≤ #(link G x) := by exact_mod_cast h3
  have hc : 2 ≤ Fintype.card α := by
    rw [← card_univ, ← card_pair hxy]; exact card_le_card (subset_univ _)
  unfold linkMeasure
  rw [show Fintype.card α - 1 = (Fintype.card α - 2) + 1 by omega, pow_succ,
    div_le_div_iff₀ two_pos (by positivity)]
  linarith

/-- The scores of all slices add up to the score of `F` on the remaining points. -/
lemma sum_slice_scores (R : Finset α) :
    ∑ C ∈ R.powerset, (score (cyl F (univ \ R) C) : ℝ)
      = 2 ^ #R * ∑ i ∈ univ \ R, ∑ A ∈ F, sgn i A := by
  have h1 : ∀ C ∈ R.powerset, (score (cyl F (univ \ R) C) : ℝ)
      = ∑ i ∈ univ \ R, ∑ A, (if A \ R ∪ C ∈ F then (1 : ℝ) else 0) * sgn i (A \ R ∪ C) :=
    fun C hC => by
      have hC := mem_powerset.1 hC
      rw [score_sum]
      have h2 : ∑ i, ∑ A, (if A ∈ cyl F (univ \ R) C then (1 : ℝ) else 0) * sgn i A
          = ∑ i ∈ univ \ R, ∑ A, (if A ∈ cyl F (univ \ R) C then (1 : ℝ) else 0) * sgn i A := by
        refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
        exact sum_free fun A => insert_mem_cyl hi
      rw [h2]
      refine sum_congr rfl fun i hi => sum_congr rfl fun A _ => ?_
      have e : A ∩ (univ \ R) = A \ R := by ext a; simp
      have hiR : i ∉ R := (mem_sdiff.1 hi).2
      have e2 : sgn i (A \ R ∪ C) = sgn i A := by
        have : i ∈ A \ R ∪ C ↔ i ∈ A := by
          have := @hC i
          simp only [mem_union, mem_sdiff]; tauto
        unfold sgn; simp only [this]
      rw [e2]; simp only [mem_cyl, e]
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_slices R (fun A => (if A ∈ F then (1 : ℝ) else 0) * sgn i A)]
  congr 1
  simp only [ite_mul, one_mul, zero_mul]; simp

/-! ## Families that depend on few points -/

/-- Members inside `K`. -/
def inside (G : Finset (Finset α)) (K : Finset α) : Finset (Finset α) := {D ∈ K.powerset | D ∈ G}

lemma card_depends {G : Finset (Finset α)} {K : Finset α} (h : ∀ A, A ∈ G ↔ A ∩ K ∈ G) :
    (#G : ℝ) = 2 ^ (Fintype.card α - #K) * #(inside G K) := by
  rw [card_real, sum_split_set (univ \ K), Finset.sdiff_sdiff_eq_self (subset_univ K)]
  have h1 : ∀ D ∈ K.powerset, ∑ C ∈ (univ \ K).powerset, (if D ∪ C ∈ G then (1 : ℝ) else 0)
      = 2 ^ (Fintype.card α - #K) * if D ∈ G then 1 else 0 := fun D hD => by
    have h2 : ∀ C ∈ (univ \ K).powerset, (if D ∪ C ∈ G then (1 : ℝ) else 0)
        = if D ∈ G then 1 else 0 := fun C hC => by
      have : (D ∪ C) ∩ K = D := by
        have a1 := mem_powerset.1 hD; have a2 := mem_powerset.1 hC
        ext a; have b1 := @a1 a; have b2 := @a2 a
        simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at b1 b2 ⊢; tauto
      have := h (D ∪ C)
      simp_all
    rw [sum_congr rfl h2, sum_const, card_powerset, card_sdiff_of_subset (subset_univ K), card_univ,
      nsmul_eq_mul]; push_cast; rfl
  rw [sum_congr rfl h1, ← mul_sum, inside, card_filter]; push_cast; rfl

lemma score_depends {G : Finset (Finset α)} {K : Finset α} (h : ∀ A, A ∈ G ↔ A ∩ K ∈ G) :
    (score G : ℝ) = 2 ^ (Fintype.card α - #K) * ∑ D ∈ inside G K, (2 * (#D : ℝ) - #K) := by
  have hfree : ∀ i ∈ univ \ K, ∀ A, insert i A ∈ G ↔ A ∈ G := fun i hi A => by
    rw [h (insert i A), h A, insert_inter_of_notMem (mem_sdiff.1 hi).2]
  have h0 : (score G : ℝ) = ∑ i ∈ K, ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn i A := by
    rw [score_sum]
    refine (sum_subset (subset_univ K) fun i _ hi => sum_free (hfree i ?_)).symm
    exact mem_sdiff.2 ⟨mem_univ i, hi⟩
  have hK : ∀ D ⊆ K, ∑ i ∈ K, sgn i D = 2 * (#D : ℝ) - #K := fun D hD => by
    have e : ∀ i, sgn i D = 2 * (if i ∈ D then (1 : ℝ) else 0) - 1 := fun i => by
      unfold sgn; split_ifs <;> norm_num
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hD]; simp
  rw [h0, sum_comm]
  have h1 : ∀ A : Finset α, ∑ i ∈ K, (if A ∈ G then (1 : ℝ) else 0) * sgn i A
      = if A ∩ K ∈ G then 2 * (#(A ∩ K) : ℝ) - #K else 0 := fun A => by
    rw [← mul_sum]
    have : ∑ i ∈ K, sgn i A = ∑ i ∈ K, sgn i (A ∩ K) := sum_congr rfl fun i hi => by
      unfold sgn; simp [hi]
    rw [this, hK _ inter_subset_right]
    by_cases hA : A ∈ G
    · simp [hA, (h A).1 hA]
    · have hA' : A ∩ K ∉ G := fun h' => hA ((h A).2 h')
      simp [hA, hA']
  rw [sum_congr rfl fun A _ => h1 A, sum_split_set (univ \ K),
    Finset.sdiff_sdiff_eq_self (subset_univ K), inside, sum_filter, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have h2 : ∀ C ∈ (univ \ K).powerset, (if (D ∪ C) ∩ K ∈ G then 2 * (#((D ∪ C) ∩ K) : ℝ) - #K else 0)
      = if D ∈ G then 2 * (#D : ℝ) - #K else 0 := fun C hC => by
    have : (D ∪ C) ∩ K = D := by
      have a1 := mem_powerset.1 hD; have a2 := mem_powerset.1 hC
      ext a; have b1 := @a1 a; have b2 := @a2 a
      simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at b1 b2 ⊢; tauto
    rw [this]
  rw [sum_congr rfl h2, sum_const, card_powerset, card_sdiff_of_subset (subset_univ K), card_univ,
    nsmul_eq_mul]; push_cast; rfl

end Sixteenth
