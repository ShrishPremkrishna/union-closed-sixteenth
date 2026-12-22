import Sixteenth.Normal
import Sixteenth.Main
import Sixteenth.Numeric

/-!
# The order of deletion and the cuts (Sections 6 and 7)

`rest W U` is the set of points left when the points of `W \ U` have been deleted.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {W U : Finset α} {O : Finset (Finset α)} {q : α}

def rest (W U : Finset α) : Finset α := univ \ (W \ U)

lemma mem_rest {x : α} : x ∈ rest W U ↔ (x ∈ W → x ∈ U) := by simp [rest]

lemma rest_self : rest W W = univ := by simp [rest]
lemma rest_empty : rest W ∅ = univ \ W := by simp [rest]

lemma notMem_rest_erase (hU : U ⊆ W) (hq : q ∈ U) : q ∉ rest W (U.erase q) := fun h =>
  notMem_erase q U (mem_rest.1 h (hU hq))

lemma rest_insert (hq : q ∈ U) : insert q (rest W (U.erase q)) = rest W U := by
  ext a
  rw [mem_insert, mem_rest, mem_rest, mem_erase]
  by_cases h : a = q
  · subst h; simp [hq]
  · simp [h]

lemma rest_inter (hU : U ⊆ W) (A : Finset α) : A ∩ rest W U ∩ W = A ∩ U := by
  ext a; have := @hU a
  simp only [mem_inter, mem_rest]; tauto

/-! ## Small links -/

lemma link_constant_one {H : Finset (Finset α)} (h : ∀ j, 1 / 3 ≤ linkMeasure H j) :
    LinkConstant H 1 := by
  intro j Z hZ _ hdis
  set S := (univ : Finset α).erase j with hS
  have hcS : #S = Fintype.card α - 1 := by rw [hS, card_erase_of_mem (mem_univ j), card_univ]
  have h1 : #Z + #(link H j) ≤ 2 ^ #S := by
    rw [← card_union_of_disjoint hdis, ← card_powerset]
    refine card_le_card (union_subset hZ fun X hX => ?_)
    have := (mem_filter.1 hX).2.1
    exact mem_powerset.2 fun a ha => mem_erase.2 ⟨by rintro rfl; exact this ha, mem_univ a⟩
  have h2 : (2 : ℝ) ^ #S ≤ 3 * #(link H j) := by
    have := h j
    rw [linkMeasure, ← hcS, div_le_div_iff₀ (by norm_num) (by positivity)] at this; linarith
  have h2 : 2 ^ #S ≤ 3 * #(link H j) := by exact_mod_cast h2
  have h3 := (prof_one_two #S).1 #Z (by omega)
  have h3 : (#Z : ℝ) ≤ prof #S #Z := by exact_mod_cast h3
  rw [one_mul]; exact h3.trans (prof_le_boundary hZ)

lemma half_scores (hh : Half F) (K : Finset α) : ∑ i ∈ K, ∑ A ∈ F, sgn i A ≤ 0 :=
  sum_nonpos fun i _ => half_sum hh i

/-- **Lemma 12.** -/
theorem Setup.thin (h : Setup F W O) (hU : U ⊆ W) (hne : U.Nonempty) :
    ∃ q ∈ U, linkMeasure (cyl F U ∅) q < 1 / 3 := by
  by_contra hcon
  push Not at hcon
  set G := cyl F U ∅ with hG
  have h0 : ∅ ∈ G := by rw [hG, mem_cyl_empty]; simpa using h.empty
  have hl : LinkConstant G 1 := link_constant_one fun x => by
    by_cases hx : x ∈ U
    · exact hcon x hx
    · have : ({x} : Finset α) ∈ G := by
        rw [hG, mem_cyl_empty, singleton_inter_of_notMem hx]; exact h.empty
      rw [linkMeasure_single this]; norm_num
  -- every slice has nonnegative score, and the scores add up to at most zero
  have hR : univ \ (univ \ U) = U := Finset.sdiff_sdiff_eq_self (subset_univ U)
  have hnn : ∀ C ∈ (univ \ U).powerset, (0 : ℝ) ≤ score (cyl F U C) := fun C _ => by
    have := score_lower (cyl_unionClosed h.union U C) (cyl_absorbs h.union U C) le_rfl hl
    simp only [sub_self, zero_div, zero_mul, neg_zero] at this
    have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
    rwa [le_div_iff₀ hN, zero_mul] at this
  have hsum := sum_slice_scores (F := F) (univ \ U)
  rw [hR] at hsum
  have hle : ∑ C ∈ (univ \ U).powerset, (score (cyl F U C) : ℝ) ≤ 0 := by
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (half_scores h.half U)
  have hz : (score G : ℝ) ≤ 0 :=
    (single_le_sum hnn (empty_mem_powerset _)).trans hle
  by_cases hex : ∃ A ∈ F, A ⊆ U ∧ A ≠ ∅
  · obtain ⟨A₀, hA₀, hA₀'⟩ := hex
    obtain ⟨A, hA, hmin⟩ := exists_min_image {A ∈ F | A ⊆ U ∧ A ≠ ∅} card
      ⟨A₀, mem_filter.2 ⟨hA₀, hA₀'⟩⟩
    obtain ⟨hAF, hAU, hAne⟩ := mem_filter.1 hA
    have hAG : A ∈ G := by rw [hG, mem_cyl_empty, inter_eq_left.2 hAU]; exact hAF
    have := score_pos (cyl_unionClosed h.union U ∅) (cyl_absorbs h.union U ∅) hl h0 hAG
      (fun X hX hXA => by
        by_cases hX0 : X = ∅
        · exact Or.inl hX0
        · right
          rw [mem_cyl_empty, inter_eq_left.2 (hXA.trans hAU)] at hX
          exact eq_of_subset_of_card_le hXA (hmin X (mem_filter.2 ⟨hX, hXA.trans hAU, hX0⟩)))
      (h.big A hAF (hAU.trans hU) hAne)
    have : (0 : ℝ) < score G := by exact_mod_cast this
    linarith
  · push Not at hex
    obtain ⟨x, hx⟩ := hne
    have hlk : link G x = ∅ := by
      refine filter_eq_empty_iff.2 fun X _ h1 => ?_
      obtain ⟨_, Y, hY, hxY, _⟩ := h1
      rw [hG, mem_cyl_empty] at hY
      have := hex _ hY inter_subset_right
      have : x ∈ Y ∩ U := mem_inter.2 ⟨hxY, hx⟩
      simp_all
    have := hcon x hx
    rw [linkMeasure, hlk] at this
    norm_num at this

/-- The next point to delete: a point whose link has least measure among all points. -/
theorem Setup.next (h : Setup F W O) (hU : U ⊆ W) (hne : U.Nonempty) :
    ∃ q ∈ U, linkMeasure (cyl F (rest W U) ∅) q < 1 / 3 ∧
      ∀ x, linkMeasure (cyl F (rest W U) ∅) q ≤ linkMeasure (cyl F (rest W U) ∅) x := by
  obtain ⟨p, hp, hp3⟩ := h.thin hU hne
  have hle : linkMeasure (cyl F (rest W U) ∅) p ≤ linkMeasure (cyl F U ∅) p := by
    refine linkMeasure_mono (fun Y hY => ?_) p
    rw [mem_cyl_empty] at hY ⊢
    rw [← rest_inter hU]; exact h.clear hY
  obtain ⟨q, _, hq⟩ := exists_min_image univ (linkMeasure (cyl F (rest W U) ∅)) ⟨p, mem_univ p⟩
  have hq3 : linkMeasure (cyl F (rest W U) ∅) q < 1 / 3 :=
    (hq p (mem_univ p)).trans_lt (hle.trans_lt hp3)
  refine ⟨q, ?_, hq3, fun x => hq x (mem_univ x)⟩
  by_contra hqU
  by_cases hqW : q ∈ W
  · have : ({q} : Finset α) ∈ cyl F (rest W U) ∅ := by
      rw [mem_cyl_empty, singleton_inter_of_notMem fun h => hqU (mem_rest.1 h hqW)]
      exact h.empty
    rw [linkMeasure_single this] at hq3; norm_num at hq3
  · obtain ⟨y, hyW, hy⟩ := h.partner hqW
    have hsub : ({q, y} : Finset α) ∩ rest W U = {q, y} := inter_eq_left.2 fun a ha => by
      rw [mem_rest]; intro haW
      rcases mem_insert.1 ha with rfl | h1
      · exact absurd haW hqW
      · rw [mem_singleton] at h1; subst h1; exact absurd haW hyW
    have hmem : ({q, y} : Finset α) ∈ cyl F (rest W U) ∅ := by rw [mem_cyl_empty, hsub]; exact hy
    by_cases hqy : q = y
    · subst hqy
      rw [pair_eq_singleton] at hmem
      rw [linkMeasure_single hmem] at hq3; norm_num at hq3
    · have := linkMeasure_pair hqy hmem; linarith

/-! ## One layer -/

/-- The layer of `q`, extended freely. -/
def lay (F : Finset (Finset α)) (W U : Finset α) (q : α) : Finset (Finset α) :=
  cyl F (rest W (U.erase q)) {q}

lemma link_eq_up (hU : U ⊆ W) (hq : q ∈ U) :
    linkMeasure (cyl F (rest W U) ∅) q = density (up (lay F W U q)) := by
  rw [← rest_insert hq]; exact linkMeasure_layer (notMem_rest_erase hU hq)

lemma lay_absorbs (hF : UnionClosed F) (hq : q ∈ U) :
    Absorbs (lay F W U q) (cyl F (rest W U) ∅) := fun X hX Y hY => by
  rw [lay, mem_cyl] at hX ⊢
  rw [mem_cyl_empty] at hY
  have : (X ∪ Y) ∩ rest W (U.erase q) ∪ {q}
      = (X ∩ rest W (U.erase q) ∪ {q}) ∪ (Y ∩ rest W U) := by
    rw [← rest_insert (W := W) hq]
    ext a; simp only [mem_union, mem_inter, mem_insert, mem_singleton]; tauto
  rw [this]; exact hF _ hX _ hY

/-- The measure `v` of a layer is a multiple of `1 / 2^(|U| - 1)`. -/
lemma Setup.dyadic (h : Setup F W O) (hU : U ⊆ W) (hq : q ∈ U) :
    ∃ k : ℕ, density (up (lay F W U q)) = k / 2 ^ (#U - 1) := by
  have hK : ∀ A, A ∈ up (lay F W U q) ↔ A ∩ U.erase q ∈ up (lay F W U q) := fun A => by
    refine ⟨fun hA => ?_, fun hA => up_mono hA inter_subset_left⟩
    obtain ⟨Y, hY, hs⟩ := mem_up.1 hA
    refine mem_up.2 ⟨Y ∩ U.erase q, ?_, inter_subset_inter_right hs⟩
    rw [lay, mem_cyl] at hY ⊢
    have := h.clear hY
    have e : (Y ∩ rest W (U.erase q) ∪ {q}) ∩ W
        = Y ∩ U.erase q ∩ rest W (U.erase q) ∪ {q} := by
      ext a; have := @hU a
      by_cases ha : a = q
      · subst ha; simp [hU hq]
      · simp only [mem_union, mem_inter, mem_rest, mem_erase, mem_singleton]; tauto
    rwa [e] at this
  refine ⟨#(inside (up (lay F W U q)) (U.erase q)), ?_⟩
  unfold density
  rw [card_depends hK, card_erase_of_mem hq]
  have hc : #U - 1 ≤ Fintype.card α := (Nat.sub_le _ _).trans (card_le_univ U)
  have : (2 : ℝ) ^ Fintype.card α = 2 ^ (Fintype.card α - (#U - 1)) * 2 ^ (#U - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this, mul_div_mul_left _ _ (by positivity)]

/-- If every point outside `W` is a member, a layer depends on the remaining points of `W` only. -/
lemma Setup.integral (h : Setup F W O) (hall : ∀ x ∉ W, {x} ∈ F) (hU : U ⊆ W) (hq : q ∈ U) :
    ∃ m k : ℤ, 2 ^ (#U - 1) * density (lay F W U q) = m ∧
      2 ^ (#U - 1) * nscore (lay F W U q) = k := by
  have hout : ∀ D : Finset α, Disjoint D W → D ∈ F := fun D hD => by
    have := union_mem_of h.union h.empty D (fun x => {x})
      fun x hx => hall x (disjoint_left.1 hD hx)
    rwa [biUnion_singleton_eq_self] at this
  have hK : ∀ A, A ∈ lay F W U q ↔ A ∩ U.erase q ∈ lay F W U q := fun A => by
    rw [lay, mem_cyl, mem_cyl]
    have e : (A ∩ rest W (U.erase q) ∪ {q}) ∩ W
        = A ∩ U.erase q ∩ rest W (U.erase q) ∪ {q} := by
      ext a; have := @hU a
      by_cases ha : a = q
      · subst ha; simp [hU hq]
      · simp only [mem_union, mem_inter, mem_rest, mem_erase, mem_singleton]; tauto
    refine ⟨fun hA => e ▸ h.clear hA, fun hA => ?_⟩
    have h1 := h.union _ hA _ (hout (A \ W) sdiff_disjoint)
    have e2 : A ∩ U.erase q ∩ rest W (U.erase q) ∪ {q} ∪ A \ W
        = A ∩ rest W (U.erase q) ∪ {q} := by
      ext a; have := @hU a
      by_cases ha : a = q
      · subst ha; simp
      · simp only [mem_union, mem_inter, mem_rest, mem_erase, mem_singleton, mem_sdiff]; tauto
    rwa [e2] at h1
  have hc : #U - 1 ≤ Fintype.card α := (Nat.sub_le _ _).trans (card_le_univ U)
  have hp : (2 : ℝ) ^ Fintype.card α = 2 ^ (Fintype.card α - (#U - 1)) * 2 ^ (#U - 1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨#(inside (lay F W U q) (U.erase q)),
    ∑ D ∈ inside (lay F W U q) (U.erase q), (2 * (#D : ℤ) - #(U.erase q)), ?_, ?_⟩
  · unfold density
    rw [card_depends hK, card_erase_of_mem hq, hp]; push_cast; field_simp
  · unfold nscore
    rw [score_depends hK, card_erase_of_mem hq, hp]; push_cast; field_simp

/-! ## Cuts -/

/-- `∑ μ(↑G_C)` over the nonempty patterns `C` on the deleted points. -/
noncomputable def slices (F : Finset (Finset α)) (W U : Finset α) : ℝ :=
  ∑ C ∈ (W \ U).powerset.erase ∅, density (up (cyl F (rest W U) C))

lemma slices_nonneg : 0 ≤ slices F W U :=
  sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma indicator_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hP : P
  · simp [hP, h hP]
  · simp only [hP, ite_false]; split_ifs <;> norm_num

/-- Deleting `q` splits a slice in two. -/
lemma split_slice {S C : Finset α} (hq : q ∉ S) :
    density (up (cyl F S C)) + density (up (cyl F S (insert q C)))
      ≤ 2 * density (up (cyl F (insert q S) C)) := by
  have h1 : (#(up (cyl F S C)) : ℝ) + #(up (cyl F S (insert q C)))
      ≤ 2 * #(up (cyl F (insert q S) C)) := by
    rw [card_real, card_real (up (cyl F S (insert q C))), card_real (up (cyl F (insert q S) C)),
      sum_univ_split q, sum_univ_split q, sum_univ_split q, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have ht := notMem_low ht
    simp only [up_free hq]
    have a1 : t ∈ up (cyl F S C) → t ∈ up (cyl F (insert q S) C) := fun h => by
      obtain ⟨Y, hY, hs⟩ := mem_up.1 h
      refine mem_up.2 ⟨Y, ?_, hs⟩
      rw [mem_cyl] at hY ⊢
      rwa [inter_insert_of_notMem fun h => ht (hs h)]
    have a2 : t ∈ up (cyl F S (insert q C)) → insert q t ∈ up (cyl F (insert q S) C) := fun h => by
      obtain ⟨Y, hY, hs⟩ := mem_up.1 h
      refine mem_up.2 ⟨insert q Y, ?_, insert_subset_insert q hs⟩
      rw [mem_cyl] at hY ⊢
      rw [← insert_inter_distrib, insert_union]
      rwa [union_insert] at hY
    have i1 := indicator_le a1
    have i2 := indicator_le a2
    linarith
  unfold density
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma slices_rec (hU : U ⊆ W) (hq : q ∈ U) :
    slices F W (U.erase q) ≤ 2 * slices F W U + density (up (lay F W U q)) := by
  have hqR : q ∉ W \ U := fun h => (mem_sdiff.1 h).2 hq
  have e : W \ U.erase q = insert q (W \ U) := by
    ext a
    simp only [mem_sdiff, mem_erase, mem_insert]
    by_cases h : a = q
    · subst h; simp [hU hq]
    · simp [h]
  have hqS := notMem_rest_erase hU hq
  let g : Finset α → ℝ := fun C => density (up (cyl F (rest W (U.erase q)) C))
  have h1 : slices F W (U.erase q) + g ∅ = ∑ C ∈ (W \ U).powerset, (g C + g (insert q C)) := by
    rw [slices, e, sum_erase_add _ _ (empty_mem_powerset _), sum_powerset_insert hqR,
      sum_add_distrib]
  rw [← sum_erase_add _ _ (empty_mem_powerset (W \ U)), insert_empty_eq] at h1
  have h2 : ∑ C ∈ (W \ U).powerset.erase ∅, (g C + g (insert q C)) ≤ 2 * slices F W U := by
    rw [slices, mul_sum]
    refine sum_le_sum fun C _ => ?_
    have := split_slice (F := F) (C := C) hqS
    rwa [rest_insert hq] at this
  have h3 : g {q} = density (up (lay F W U q)) := rfl
  linarith

/-- **Lemma 14**, in terms of `slices`. -/
theorem Setup.cut (h : Setup F W O) {v : ℝ} (hv0 : 0 ≤ v) (hv : v < 1 / 3)
    (hl : ∀ x, v ≤ linkMeasure (cyl F (rest W U) ∅) x) :
    nscore (cyl F (rest W U) ∅) ≤ 9 / 4 * (1 / 3 - v) * slices F W U := by
  have hlc := link_constant (H := cyl F (rest W U) ∅) hv hv0 hl
  have hv1 : 0 < 1 - v := by linarith
  have hlam : 2 * v / (1 - v) ≤ 1 := by rw [div_le_one hv1]; linarith
  have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have hsum := sum_slice_scores (F := F) (W \ U)
  change ∑ C ∈ (W \ U).powerset, (score (cyl F (rest W U) C) : ℝ) = _ at hsum
  have hle : ∑ C ∈ (W \ U).powerset, nscore (cyl F (rest W U) C) ≤ 0 := by
    unfold nscore
    rw [← sum_div, hsum]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (half_scores h.half _)) hN.le
  rw [← sum_erase_add _ _ (empty_mem_powerset (W \ U))] at hle
  have h1 : -((1 - 2 * v / (1 - v)) / 2 * slices F W U)
      ≤ ∑ C ∈ (W \ U).powerset.erase ∅, nscore (cyl F (rest W U) C) := by
    rw [slices, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun C _ => score_lower (cyl_unionClosed h.union _ C)
      (cyl_absorbs h.union _ C) hlam hlc
  have h2 : (1 - 2 * v / (1 - v)) / 2 ≤ 9 / 4 * (1 / 3 - v) := by
    have e : (1 - 2 * v / (1 - v)) / 2 = (1 - 3 * v) / (2 * (1 - v)) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]; nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (slices_nonneg (F := F) (W := W) (U := U))
  linarith

/-! ## The whole chain -/

lemma cyl_univ : cyl F univ ∅ = F := by ext A; simp [mem_cyl]

lemma column_layer {S : Finset α} (hq : q ∉ S) :
    (∑ A ∈ cyl F (insert q S) ∅, sgn q A) / 2 ^ Fintype.card α
      = (density (cyl F S {q}) - density (cyl F S ∅)) / 2 := by
  have h1 : ∑ A ∈ cyl F (insert q S) ∅, sgn q A
      = ∑ A, (if A ∈ cyl F (insert q S) ∅ then (1 : ℝ) else 0) * sgn q A := by
    simp only [ite_mul, one_mul, zero_mul]; simp
  have h2 := sum_mul_sgn (mem_univ q)
    (fun A => if A ∈ cyl F (insert q S) ∅ then (1 : ℝ) else 0)
  rw [powerset_univ] at h2
  have h3 : ∑ A ∈ cyl F (insert q S) ∅, sgn q A = ((#(cyl F S {q}) : ℝ) - #(cyl F S ∅)) / 2 := by
    rw [h1, h2, card_real (cyl F S {q}), card_real (cyl F S ∅), sum_univ_split q,
      sum_univ_split q, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun t ht => ?_
    have ht := notMem_low ht
    simp only [cyl_low hq ht, cyl_high ht, insert_mem_cyl hq]; ring
  rw [h3]; unfold density; ring

theorem Setup.trace (h : Setup F W O) (hne : W.Nonempty) {e : ℝ}
    (he : density (cyl F (univ \ W) ∅) ≤ e) :
    ∃ (f T b s v : ℕ → ℝ) (p : α), Trace #W e f T b s v ∧ f 0 = density F ∧ p ∈ W ∧
      (T 1 + s 0) / 2 = nscore F - (∑ A ∈ F, sgn p A) / 2 ^ Fintype.card α ∧
      ((∀ x ∉ W, {x} ∈ F) → Integral #W b s) := by
  have : Nonempty α := ⟨hne.choose⟩
  have hex : ∀ V : Finset α, ∃ q, V ⊆ W → V.Nonempty → q ∈ V ∧
      linkMeasure (cyl F (rest W V) ∅) q < 1 / 3 ∧
      ∀ x, linkMeasure (cyl F (rest W V) ∅) q ≤ linkMeasure (cyl F (rest W V) ∅) x := fun V => by
    by_cases hV : V ⊆ W ∧ V.Nonempty
    · obtain ⟨q, h1, h2, h3⟩ := h.next hV.1 hV.2
      exact ⟨q, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨Classical.arbitrary α, fun h1 h2 => absurd ⟨h1, h2⟩ hV⟩
  choose c hc using hex
  let V : ℕ → Finset α := fun j => Nat.rec W (fun _ X => X.erase (c X)) j
  have V0 : V 0 = W := rfl
  have Vs : ∀ j, V (j + 1) = (V j).erase (c (V j)) := fun _ => rfl
  have hV : ∀ j, j ≤ #W → V j ⊆ W ∧ #(V j) = #W - j := fun j => by
    induction j with
    | zero => intro _; exact ⟨subset_rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hn : (V j).Nonempty := card_pos.1 (by omega)
      refine ⟨(Vs j ▸ erase_subset _ _).trans h1, ?_⟩
      rw [Vs, card_erase_of_mem (hc _ h1 hn).1, h2]; omega
  have hstep : ∀ j < #W, V j ⊆ W ∧ c (V j) ∈ V j ∧
      density (up (lay F W (V j) (c (V j)))) < 1 / 3 ∧
      ∀ x, density (up (lay F W (V j) (c (V j)))) ≤ linkMeasure (cyl F (rest W (V j)) ∅) x :=
    fun j hj => by
      obtain ⟨h1, h2⟩ := hV j hj.le
      obtain ⟨h3, h4, h5⟩ := hc _ h1 (card_pos.1 (by omega))
      rw [link_eq_up h1 h3] at h4 h5
      exact ⟨h1, h3, h4, h5⟩
  have hv0 : ∀ G : Finset (Finset α), 0 ≤ density G := fun G =>
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hlayer := fun j (hj : j < #W) =>
    layer_estimates (lay F W (V j) (c (V j))) (cyl F (rest W (V j)) ∅)
      (cyl_unionClosed h.union _ _) (lay_absorbs h.union (hstep j hj).2.1) (hstep j hj).2.2.1
      (hstep j hj).2.2.2
  have hslice : ∀ j ≤ #W, slices F W (V j) ≤ (2 ^ j - 1) / 3 := fun j => by
    induction j with
    | zero => intro _; simp [V0, slices]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3, _⟩ := hstep j hj
      have h4 := slices_rec (F := F) h1 h2
      have h5 := ih (by omega)
      rw [Vs, pow_succ]; linarith
  have hrec : ∀ j < #W, insert (c (V j)) (rest W (V (j + 1))) = rest W (V j) ∧
      c (V j) ∉ rest W (V (j + 1)) := fun j hj => by
    obtain ⟨h1, h2, _⟩ := hstep j hj
    rw [Vs]; exact ⟨rest_insert h2, notMem_rest_erase h1 h2⟩
  have hT_rec : ∀ j < #W, nscore (cyl F (rest W (V j)) ∅)
      = (nscore (cyl F (rest W (V (j + 1))) ∅) + nscore (lay F W (V j) (c (V j)))
        + density (lay F W (V j) (c (V j))) - density (cyl F (rest W (V (j + 1))) ∅)) / 2 :=
    fun j hj => by
      obtain ⟨h1, h2⟩ := hrec j hj
      have := nscore_rec (F := F) h2
      rw [h1] at this; exact this
  have hW0 : 0 < #W := card_pos.2 hne
  have hstar : (nscore (cyl F (rest W (V 1)) ∅) + nscore (lay F W (V 0) (c (V 0)))) / 2
      = nscore F - (∑ A ∈ F, sgn (c W) A) / 2 ^ Fintype.card α := by
    have h1 := hT_rec 0 hW0
    obtain ⟨h2, h3⟩ := hrec 0 hW0
    have h4 := column_layer (F := F) h3
    rw [h2, V0, rest_self, cyl_univ] at h4
    rw [V0, rest_self, cyl_univ] at h1
    have h5 : density (lay F W W (c W)) = density (cyl F (rest W (V 1)) {c W}) := rfl
    rw [V0]; rw [h5] at h1; simp only [zero_add] at h1 h4; linarith
  refine ⟨fun j => density (cyl F (rest W (V j)) ∅), fun j => nscore (cyl F (rest W (V j)) ∅),
    fun j => density (lay F W (V j) (c (V j))), fun j => nscore (lay F W (V j) (c (V j))),
    fun j => density (up (lay F W (V j) (c (V j)))), c W, ?_, ?_, (hstep 0 hW0).2.1, hstar, ?_⟩
  · have hend : V #W = ∅ := card_eq_zero.1 (by rw [(hV _ le_rfl).2, Nat.sub_self])
    refine ⟨fun j hj => ?_, hT_rec, ?_, ?_, fun j hj => (hlayer j hj).1,
      fun j hj => (hlayer j hj).2.1, fun j hj => (hlayer j hj).2.2.1,
      fun j hj => (hlayer j hj).2.2.2.1, fun j hj => (hlayer j hj).2.2.2.2, fun j _ => hv0 _,
      fun j hj => ?_, fun j hj => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hrec j hj
      have := density_rec (F := F) h2
      rw [h1] at this; exact this
    · simp only [hend, rest_empty]; exact ⟨hv0 _, he⟩
    · simp only [hend, rest_empty]; exact h.outer_score
    · obtain ⟨h1, h2, h3, _⟩ := hstep j hj
      obtain ⟨k, hk⟩ := h.dyadic h1 h2
      rw [(hV j hj.le).2, show #W - j - 1 = #W - 1 - j by omega] at hk
      refine ⟨k, hk, ?_⟩
      rw [hk, div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
      have : (3 : ℝ) * k < 2 ^ (#W - 1 - j) := by linarith
      exact_mod_cast this
    · obtain ⟨_, _, h3, h4⟩ := hstep j hj
      have h5 := h.cut (hv0 _) h3 h4
      have h6 := mul_le_mul_of_nonneg_left (hslice j hj.le)
        (by linarith : 0 ≤ 9 / 4 * (1 / 3 - density (up (lay F W (V j) (c (V j))))))
      refine h5.trans (h6.trans_eq (by ring))
    · have h1 : nscore F - (∑ A ∈ F, sgn (c W) A) / 2 ^ Fintype.card α ≤ 0 := by
        have h2 : (score F : ℝ) = ∑ i, ∑ A ∈ F, sgn i A := by rw [score_eq, sum_comm]
        rw [nscore, h2, ← sub_div, ← add_sum_erase _ _ (mem_univ (c W)), add_sub_cancel_left]
        exact div_nonpos_of_nonpos_of_nonneg (half_scores h.half _) (by positivity)
      rw [← hstar] at h1
      change nscore (cyl F (rest W (V 1)) ∅) + nscore (lay F W (V 0) (c (V 0))) ≤ 0
      linarith
  · simp only [V0, rest_self, cyl_univ]
  · intro hall j hj
    obtain ⟨h1, h2, _⟩ := hstep j hj
    have := h.integral hall h1 h2
    rwa [(hV j hj.le).2, show #W - j - 1 = #W - 1 - j by omega] at this

end Sixteenth
