import Sixteenth.Chain

/-! At most eight residual points, and the end of the proof (Sections 5 and 8). -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {W : Finset α} {O : Finset (Finset α)}

/-- Every point is used, and different points lie in different members. -/
structure Separated (F : Finset (Finset α)) : Prop where
  used : ∀ x, ∃ A ∈ F, x ∈ A
  distinct : ∀ x y, (∀ A ∈ F, x ∈ A ↔ y ∈ A) → x = y

/-- Without residual points every single point is a member. -/
lemma Setup.single_of_empty (h : Setup F ∅ O) (hs : Separated F) (x : α) : {x} ∈ F := by
  obtain ⟨X, hX, hxX⟩ : ∃ X ∈ O, x ∈ X := by
    have : x ∈ univ \ (∅ : Finset α) := by simp
    rw [h.cover] at this
    exact mem_biUnion.1 this
  have hin : ∀ A ∈ F, A ∩ X ∈ F := fun A hA => by
    have h1 := h.clear_many (O.erase X) (erase_subset X O) A hA
    have : A \ (O.erase X).biUnion id = A ∩ X := by
      ext a
      have ha : a ∈ univ \ (∅ : Finset α) := by simp
      rw [h.cover] at ha
      obtain ⟨Y, hY, haY⟩ := mem_biUnion.1 ha
      simp only [mem_sdiff, mem_inter, mem_biUnion, mem_erase, id, not_exists, not_and, and_imp]
      refine and_congr_right fun _ => ⟨fun h2 => ?_, fun h2 Z hZX hZ haZ => ?_⟩
      · by_cases hYX : Y = X
        · subst hYX; exact haY
        · exact absurd haY (h2 Y hYX hY)
      · exact disjoint_left.1 (h.disj Z hZ X hX hZX) haZ h2
    rwa [this] at h1
  obtain ⟨a, b, rfl⟩ := h.shape X hX
  obtain ⟨y, hy⟩ : ∃ y, ({a, b} : Finset α) = {x, y} := by
    rcases mem_insert.1 hxX with rfl | h3
    · exact ⟨b, rfl⟩
    · rw [mem_singleton] at h3; subst h3; exact ⟨a, pair_comm a x⟩
  rw [hy] at hin hX
  by_cases hxy : x = y
  · subst hxy; have := h.mem _ hX; rwa [pair_eq_singleton] at this
  have hnot : ¬∀ A ∈ F, x ∈ A ↔ y ∈ A := fun h2 => hxy (hs.distinct x y h2)
  push Not at hnot
  obtain ⟨A, hA, h2⟩ := hnot
  have h3 := hin A hA
  rcases h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · have : A ∩ {x, y} = {x} := by
      ext c; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h6, rfl | rfl⟩; exacts [rfl, absurd h6 h5]
      · rintro rfl; exact ⟨h4, Or.inl rfl⟩
    rwa [this] at h3
  · have : A ∩ {x, y} = {y} := by
      ext c; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h6, rfl | rfl⟩; exacts [absurd h6 h4, rfl]
      · rintro rfl; exact ⟨h5, Or.inr rfl⟩
    rw [this] at h3
    have hyy : ({y, y} : Finset α) ∈ F := by rwa [pair_eq_singleton]
    have h6 := clear_pair h.union h.half hyy (h.mem _ hX)
    have e : ({x, y} : Finset α) \ {y, y} = {x} := by
      ext c; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h3 | h3, h4⟩; exacts [h3, absurd (Or.inl h3) h4]
      · rintro rfl; exact ⟨Or.inl rfl, by simp [hxy]⟩
    rwa [e] at h6

lemma Setup.top (h : Setup F W O) (hs : Separated F) : W ∈ F := by
  choose g hg hxg using hs.used
  have := union_mem_of h.union h.empty W (fun x => g x ∩ W) fun x _ => h.clear (hg x)
  have e : W.biUnion (fun x => g x ∩ W) = W := by
    ext a; simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun ha => ⟨a, ha, hxg a, ha⟩⟩
  rwa [e] at this

/-- **Lemma 11 (iv).** -/
theorem Setup.seven_le (h : Setup F W O) (hs : Separated F) (hne : W.Nonempty) : 7 ≤ #W := by
  by_contra hlt
  have hW := h.top hs
  have hW3 := h.big W hW subset_rfl hne.ne_empty
  let g : Finset α → ℝ := fun A => 2 * #(A ∩ W) - #W
  have hsum : ∑ A ∈ F, g A ≤ 0 := by
    have h1 := half_scores h.half W
    rw [sum_comm] at h1
    refine le_of_eq_of_le (sum_congr rfl fun A _ => ?_) h1
    have e : ∀ i, sgn i A = 2 * (if i ∈ A then (1 : ℝ) else 0) - 1 := fun i => by
      unfold sgn; split_ifs <;> norm_num
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]; simp [g]
  -- the middle members
  set M := {A ∈ F | A ∩ W ≠ ∅ ∧ A ∩ W ≠ W} with hM
  have h3 : ∀ A ∈ M, 3 ≤ #(A ∩ W) := fun A hA => by
    obtain ⟨hA, h1, _⟩ := mem_filter.1 hA
    exact h.big _ (h.clear hA) inter_subset_right h1
  have hMnn : ∀ A ∈ M, 0 ≤ g A := fun A hA => by
    have h4 : (3 : ℝ) ≤ #(A ∩ W) := by exact_mod_cast h3 A hA
    have h5 : (#W : ℝ) ≤ 6 := by exact_mod_cast (by omega : #W ≤ 6)
    simp only [g]; linarith
  have hinj : #{A ∈ F | A ∩ W = ∅} ≤ #{A ∈ F | A ∩ W = W} := by
    refine card_le_card_of_injOn (fun A => A ∪ W) (fun A hA => ?_) fun A hA B hB he => ?_
    · have hA := mem_filter.1 (mem_coe.1 hA)
      exact mem_coe.2 (mem_filter.2 ⟨h.union _ hA.1 _ hW, by
        rw [union_inter_distrib_right, inter_self]; exact union_eq_right.2 inter_subset_right⟩)
    · have hA := (mem_filter.1 (mem_coe.1 hA)).2
      have hB := (mem_filter.1 (mem_coe.1 hB)).2
      have he : A ∪ W = B ∪ W := he
      rw [← union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.2 hA), he,
        union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.2 hB)]
  have hsplit : ∑ A ∈ F, g A = ∑ A ∈ M, g A
      + #W * ((#{A ∈ F | A ∩ W = W} : ℝ) - #{A ∈ F | A ∩ W = ∅}) := by
    have e : ∀ A ∈ F, g A = (if A ∩ W ≠ ∅ ∧ A ∩ W ≠ W then g A else 0)
        + #W * ((if A ∩ W = W then (1 : ℝ) else 0) - if A ∩ W = ∅ then 1 else 0) := fun A _ => by
      have hWne := hne.ne_empty
      by_cases h1 : A ∩ W = ∅
      · have : ∅ ≠ W := fun h => hWne h.symm
        simp [g, h1, this]
      · by_cases h2 : A ∩ W = W
        · simp only [g, h2, hWne, ne_eq, not_true_eq_false, and_false, ite_false, ite_true]; ring
        · simp [h1, h2]
    have e1 : ∑ A ∈ F, ((if A ∩ W = W then (1 : ℝ) else 0) - if A ∩ W = ∅ then 1 else 0)
        = (#{A ∈ F | A ∩ W = W} : ℝ) - #{A ∈ F | A ∩ W = ∅} := by
      rw [sum_sub_distrib, sum_boole, sum_boole]
    have e2 : ∑ A ∈ F, (if A ∩ W ≠ ∅ ∧ A ∩ W ≠ W then g A else 0) = ∑ A ∈ M, g A :=
      (sum_filter _ _).symm
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, e1, e2]
  have hd : (0 : ℝ) ≤ #W * ((#{A ∈ F | A ∩ W = W} : ℝ) - #{A ∈ F | A ∩ W = ∅}) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast hinj))
  have hzero : ∀ A ∈ M, g A = 0 := by
    have h4 : ∑ A ∈ M, g A = 0 :=
      le_antisymm (by rw [hsplit] at hsum; linarith) (sum_nonneg hMnn)
    exact (sum_eq_zero_iff_of_nonneg hMnn).1 h4
  have h6 : ∀ A ∈ M, #(A ∩ W) = 3 ∧ #W = 6 := fun A hA => by
    have h4 := hzero A hA
    have h5 := h3 A hA
    simp only [g] at h4
    have h4 : 2 * #(A ∩ W) = #W := by
      have : 2 * (#(A ∩ W) : ℝ) = #W := by linarith
      exact_mod_cast this
    omega
  -- two points with the same members
  have hcase : ∀ A ∈ F, A ∩ W = ∅ ∨ A ∩ W = W ∨ A ∈ M := fun A hA => by
    by_cases h1 : A ∩ W = ∅
    · exact Or.inl h1
    · by_cases h2 : A ∩ W = W
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (mem_filter.2 ⟨hA, h1, h2⟩))
  have hmem : ∀ {x : α}, x ∈ W → ∀ A, (x ∈ A ↔ x ∈ A ∩ W) := fun hx A => by simp [hx]
  by_cases hMe : M = ∅
  · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #W)
    refine hxy (hs.distinct x y fun A hA => ?_)
    rw [hmem hx, hmem hy]
    rcases hcase A hA with h1 | h1 | h1
    · simp [h1]
    · simp [h1, hx, hy]
    · rw [hMe] at h1; exact absurd h1 (notMem_empty A)
  · obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.1 hMe
    obtain ⟨hT, hW6⟩ := h6 A₀ hA₀
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #(A₀ ∩ W))
    have hxW := (mem_inter.1 hx).2
    have hyW := (mem_inter.1 hy).2
    refine hxy (hs.distinct x y fun A hA => ?_)
    rw [hmem hxW, hmem hyW]
    rcases hcase A hA with h1 | h1 | h1
    · simp [h1]
    · simp [h1, hxW, hyW]
    · have hT' := (h6 A h1).1
      have hU : A₀ ∩ W ∪ A ∩ W ∈ F :=
        h.union _ (h.clear (mem_filter.1 hA₀).1) _ (h.clear hA)
      have hsub : A₀ ∩ W ∪ A ∩ W ⊆ W := union_subset inter_subset_right inter_subset_right
      have hUW : (A₀ ∩ W ∪ A ∩ W) ∩ W = A₀ ∩ W ∪ A ∩ W := inter_eq_left.2 hsub
      rcases hcase _ hU with h2 | h2 | h2
      · rw [hUW] at h2
        have : x ∈ A₀ ∩ W ∪ A ∩ W := mem_union_left _ hx
        rw [h2] at this; exact absurd this (notMem_empty x)
      · rw [hUW] at h2
        have h3 := card_union_add_card_inter (A₀ ∩ W) (A ∩ W)
        rw [h2, hT, hT', hW6] at h3
        have h4 : (A₀ ∩ W) ∩ (A ∩ W) = ∅ := card_eq_zero.1 (by omega)
        have h5 := disjoint_iff_inter_eq_empty.2 h4
        exact iff_of_false (disjoint_left.1 h5 hx) (disjoint_left.1 h5 hy)
      · have h3 := (h6 _ h2).1
        rw [hUW] at h3
        have e1 := eq_of_subset_of_card_le
          (subset_union_left : A₀ ∩ W ⊆ A₀ ∩ W ∪ A ∩ W) (by omega)
        have e2 := eq_of_subset_of_card_le
          (subset_union_right : A ∩ W ⊆ A₀ ∩ W ∪ A ∩ W) (by omega)
        rw [e2, ← e1]; exact iff_of_true hx hy

/-! ## Seven or eight residual points without pairs -/

/-- The members inside `W`. -/
structure Small (G : Finset (Finset α)) (W : Finset α) : Prop where
  sub : ∀ D ∈ G, D ⊆ W
  union : UnionClosed G
  empty : ∅ ∈ G
  top : W ∈ G
  big : ∀ D ∈ G, D ≠ ∅ → 3 ≤ #D
  distinct : ∀ x ∈ W, ∀ y ∈ W, (∀ D ∈ G, x ∈ D ↔ y ∈ D) → x = y

/-- Number of members containing `x`. -/
def freq (G : Finset (Finset α)) (x : α) : ℕ := #{D ∈ G | x ∈ D}

/-- The largest member avoiding `x`. -/
def avoid (G : Finset (Finset α)) (x : α) : Finset α := ({D ∈ G | x ∉ D}).biUnion id

section
variable {G : Finset (Finset α)}

lemma Small.avoid_mem (h : Small G W) (x : α) : avoid G x ∈ G :=
  union_mem_of h.union h.empty _ id fun _ hD => (mem_filter.1 hD).1

lemma notMem_avoid (x : α) : x ∉ avoid G x := fun h => by
  obtain ⟨D, hD, hx⟩ := mem_biUnion.1 h
  exact (mem_filter.1 hD).2 hx

/-- A point at least as frequent as `x`, and different from it, lies in a member avoiding `x`. -/
lemma Small.mem_avoid (h : Small G W) {x y : α} (hx : x ∈ W) (hy : y ∈ W) (hxy : y ≠ x)
    (hf : freq G x ≤ freq G y) : y ∈ avoid G x := by
  by_contra hcon
  have hsub : {D ∈ G | y ∈ D} ⊆ {D ∈ G | x ∈ D} := fun D hD => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hD
    refine mem_filter.2 ⟨h1, ?_⟩
    by_contra h3
    exact hcon (mem_biUnion.2 ⟨D, mem_filter.2 ⟨h1, h3⟩, h2⟩)
  have he := eq_of_subset_of_card_le hsub hf
  refine hxy (h.distinct y hy x hx fun D hD => ?_)
  have := Finset.ext_iff.1 he D
  simpa [hD] using this

lemma Small.sum_card (h : Small G W) : ∑ D ∈ G, #D = ∑ x ∈ W, freq G x := by
  simp only [freq, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (h.sub D hD)]

lemma Small.sum_lower (h : Small G W) {Q : Finset (Finset α)} (hQ : Q ⊆ G) (h0 : ∅ ∉ Q) :
    ∑ D ∈ Q, #D + 3 * (#G - (#Q + 1)) ≤ ∑ D ∈ G, #D := by
  have hins : insert ∅ Q ⊆ G := insert_subset h.empty hQ
  rw [← sum_sdiff hins, sum_insert h0, card_empty, zero_add, add_comm]
  refine Nat.add_le_add_right ?_ _
  have h1 : #(G \ insert ∅ Q) = #G - (#Q + 1) := by
    rw [card_sdiff_of_subset hins, card_insert_of_notMem h0]
  rw [← h1, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun D hD => ?_
  obtain ⟨h2, h3⟩ := mem_sdiff.1 hD
  exact h.big D h2 fun h4 => h3 (h4 ▸ mem_insert_self ∅ Q)

/-- The staircase for `w = 7`. -/
theorem Small.no_eight (h : Small G W) (hW : #W = 7) (hG : #G = 8)
    (hf : ∀ x ∈ W, 2 * freq G x ≤ #G) : False := by
  obtain ⟨x, hx, hx'⟩ := exists_min_image W (freq G) (card_pos.1 (by omega))
  have c1 : #(W.erase x) = 6 := by rw [card_erase_of_mem hx, hW]
  obtain ⟨y, hy, hy'⟩ := exists_min_image (W.erase x) (freq G) (card_pos.1 (by omega))
  have c2 : #((W.erase x).erase y) = 5 := by rw [card_erase_of_mem hy, c1]
  obtain ⟨z, hz, hz'⟩ := exists_min_image ((W.erase x).erase y) (freq G) (card_pos.1 (by omega))
  have c3 : #(((W.erase x).erase y).erase z) = 4 := by rw [card_erase_of_mem hz, c2]
  have hyW := mem_of_mem_erase hy
  have hz1 := mem_of_mem_erase hz
  have hzW := mem_of_mem_erase hz1
  have s1 : W.erase x ⊆ avoid G x := fun a ha =>
    h.mem_avoid hx (mem_of_mem_erase ha) (ne_of_mem_erase ha) (hx' a (mem_of_mem_erase ha))
  have s2 : (W.erase x).erase y ⊆ avoid G y := fun a ha =>
    h.mem_avoid hyW (mem_of_mem_erase (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      (hy' a (mem_of_mem_erase ha))
  have s3 : ((W.erase x).erase y).erase z ⊆ avoid G z := fun a ha =>
    h.mem_avoid hzW (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ha)))
      (ne_of_mem_erase ha) (hz' a (mem_of_mem_erase ha))
  have k1 := card_le_card s1
  have k2 := card_le_card s2
  have k3 := card_le_card s3
  have d12 : avoid G x ≠ avoid G y := fun he => notMem_avoid y (he ▸ s1 hy)
  have d13 : avoid G x ≠ avoid G z := fun he => notMem_avoid z (he ▸ s1 hz1)
  have d23 : avoid G y ≠ avoid G z := fun he => notMem_avoid z (he ▸ s2 hz)
  have dW : ∀ a ∈ W, W ≠ avoid G a := fun a ha he => notMem_avoid a (he ▸ ha)
  have hQ : ({W, avoid G x, avoid G y, avoid G z} : Finset (Finset α)) ⊆ G := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl
    exacts [h.top, h.avoid_mem _, h.avoid_mem _, h.avoid_mem _]
  have n1 : W ∉ ({avoid G x, avoid G y, avoid G z} : Finset (Finset α)) := by
    simp [dW x hx, dW y hyW, dW z hzW]
  have n2 : avoid G x ∉ ({avoid G y, avoid G z} : Finset (Finset α)) := by simp [d12, d13]
  have n3 : avoid G y ∉ ({avoid G z} : Finset (Finset α)) := by simp [d23]
  have hne : ∅ ∉ ({W, avoid G x, avoid G y, avoid G z} : Finset (Finset α)) := by
    intro h0
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h0 | h0 | h0 | h0 <;> (have := congrArg card h0; rw [card_empty] at this; omega)
  have hlow := h.sum_lower hQ hne
  rw [sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton, card_insert_of_notMem n1,
    card_insert_of_notMem n2, card_insert_of_notMem n3, card_singleton, h.sum_card] at hlow
  have hup : ∑ a ∈ W, freq G a ≤ ∑ _a ∈ W, 4 := sum_le_sum fun a ha => by
    have := hf a ha; omega
  rw [sum_const, hW, smul_eq_mul] at hup
  omega

/-- The count for `w = 8`. -/
theorem Small.no_sixteen (h : Small G W) (hW : #W = 8) (hG : #G = 16)
    (hf : ∀ x ∈ W, 2 * freq G x ≤ #G) {p : α} (hp : p ∈ W)
    (hb : ∀ x ∈ W.erase p, freq G x = 8) : False := by
  have c1 : #(W.erase p) = 7 := by rw [card_erase_of_mem hp, hW]
  have s1 : ∀ x ∈ W.erase p, (W.erase p).erase x ⊆ avoid G x := fun x hx a ha =>
    h.mem_avoid (mem_of_mem_erase hx) (mem_of_mem_erase (mem_of_mem_erase ha))
      (ne_of_mem_erase ha) (by rw [hb x hx, hb a (mem_of_mem_erase ha)])
  have k1 : ∀ x ∈ W.erase p, 6 ≤ #(avoid G x) := fun x hx => by
    have := card_le_card (s1 x hx); rw [card_erase_of_mem hx, c1] at this; exact this
  have hinj : Set.InjOn (avoid G) (W.erase p : Finset α) := fun x hx y hy he => by
    by_contra hne
    have : y ∈ avoid G x := s1 x hx (mem_erase.2 ⟨fun h => hne h.symm, hy⟩)
    exact notMem_avoid y (he ▸ this)
  set Q := (W.erase p).image (avoid G) with hQdef
  have cQ : #Q = 7 := by rw [hQdef, card_image_of_injOn hinj, c1]
  have n1 : W ∉ Q := fun h1 => by
    obtain ⟨x, hx, he⟩ := mem_image.1 h1
    exact notMem_avoid x (he ▸ mem_of_mem_erase hx)
  have hQ : insert W Q ⊆ G := insert_subset h.top fun D hD => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 hD; exact h.avoid_mem x
  have hne : ∅ ∉ insert W Q := fun h0 => by
    rcases mem_insert.1 h0 with h0 | h0
    · have := congrArg card h0; rw [card_empty, hW] at this; omega
    · obtain ⟨x, hx, he⟩ := mem_image.1 h0
      have := k1 x hx; rw [he, card_empty] at this; omega
  have hlow := h.sum_lower hQ hne
  have hsumQ : 42 ≤ ∑ D ∈ Q, #D := by
    have : ∑ _D ∈ Q, 6 ≤ ∑ D ∈ Q, #D := sum_le_sum fun D hD => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hD; exact k1 x hx
    rw [sum_const, cQ, smul_eq_mul] at this; omega
  rw [sum_insert n1, card_insert_of_notMem n1, cQ, h.sum_card] at hlow
  have hup : ∑ a ∈ W, freq G a ≤ ∑ _a ∈ W, 8 := sum_le_sum fun a ha => by
    have := hf a ha; omega
  rw [sum_const, hW, smul_eq_mul] at hup
  omega

end

/-! ## Passing to the members inside `W` -/

section
variable (h : Setup F W O) (hall : ∀ x ∉ W, {x} ∈ F)
include h hall

lemma Setup.depends (A : Finset α) : A ∈ F ↔ A ∩ W ∈ F := by
  refine ⟨fun hA => h.clear hA, fun hA => ?_⟩
  have h1 := union_mem_of h.union h.empty (A \ W) (fun x => {x})
    fun x hx => hall x (mem_sdiff.1 hx).2
  rw [biUnion_singleton_eq_self] at h1
  have := h.union _ hA _ h1
  have e : A ∩ W ∪ A \ W = A := by ext a; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  rwa [e] at this

lemma Setup.small (hs : Separated F) : Small (inside F W) W := by
  have hm : ∀ D, D ∈ inside F W ↔ D ⊆ W ∧ D ∈ F := fun D => by simp [inside]
  refine ⟨fun D hD => ((hm D).1 hD).1, fun D hD E hE => ?_, (hm _).2 ⟨empty_subset _, h.empty⟩,
    (hm _).2 ⟨subset_rfl, h.top hs⟩, fun D hD h0 => ?_, fun x hx y hy hxy => ?_⟩
  · have h1 := (hm D).1 hD; have h2 := (hm E).1 hE
    exact (hm _).2 ⟨union_subset h1.1 h2.1, h.union _ h1.2 _ h2.2⟩
  · have h1 := (hm D).1 hD; exact h.big D h1.2 h1.1 h0
  · refine hs.distinct x y fun A hA => ?_
    have := hxy (A ∩ W) ((hm _).2 ⟨inter_subset_right, h.clear hA⟩)
    simpa [hx, hy] using this

lemma Setup.freq_eq {x : α} (hx : x ∈ W) :
    (#{A ∈ F | x ∈ A} : ℝ) = 2 ^ (Fintype.card α - #W) * freq (inside F W) x := by
  rw [card_depends (K := W) (G := {A ∈ F | x ∈ A}) fun A => by
    simp only [mem_filter, mem_inter, hx, and_true]; rw [h.depends hall A]]
  congr 3
  ext D; simp only [inside, mem_filter]; tauto

lemma Setup.density_small : density F = #(inside F W) / 2 ^ #W := by
  have hp : (2 : ℝ) ^ Fintype.card α = 2 ^ (Fintype.card α - #W) * 2 ^ #W := by
    rw [← pow_add]; congr 1; have := card_le_univ W; omega
  unfold density
  rw [card_depends (h.depends hall), hp, mul_div_mul_left _ _ (by positivity)]

lemma Setup.half_small {x : α} (hx : x ∈ W) : 2 * freq (inside F W) x ≤ #(inside F W) := by
  have h1 : 2 * (#{A ∈ F | x ∈ A} : ℝ) ≤ #F := by exact_mod_cast h.half x
  rw [h.freq_eq hall hx, card_depends (h.depends hall)] at h1
  have hp : (0 : ℝ) < 2 ^ (Fintype.card α - #W) := by positivity
  have h2 : 2 * (freq (inside F W) x : ℝ) ≤ #(inside F W) := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hp
    linarith
  exact_mod_cast h2

/-- `S_*` in terms of the frequencies inside `W`. -/
lemma Setup.star_small {p : α} (hp : p ∈ W) :
    nscore F - (∑ A ∈ F, sgn p A) / 2 ^ Fintype.card α
      = -(∑ x ∈ W.erase p, ((#(inside F W) - 2 * freq (inside F W) x : ℤ) : ℝ)) / 2 ^ #W := by
  have hpw : (2 : ℝ) ^ Fintype.card α = 2 ^ (Fintype.card α - #W) * 2 ^ #W := by
    rw [← pow_add]; congr 1; have := card_le_univ W; omega
  have h1 : (score F : ℝ) = ∑ x ∈ W, ∑ A ∈ F, sgn x A := by
    rw [score_eq, sum_comm]
    refine (sum_subset (subset_univ W) fun x _ hx => ?_).symm
    have hfree : ∀ A, insert x A ∈ F ↔ A ∈ F := fun A => by
      rw [h.depends hall (insert x A), insert_inter_of_notMem hx, ← h.depends hall]
    have := sum_free hfree
    simpa only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] using this
  have h2 : ∀ x ∈ W, ∑ A ∈ F, sgn x A
      = -(2 ^ (Fintype.card α - #W) * ((#(inside F W) : ℝ) - 2 * freq (inside F W) x)) :=
    fun x hx => by
      have e : ∀ A, sgn x A = 2 * (if x ∈ A then (1 : ℝ) else 0) - 1 := fun A => by
        unfold sgn; split_ifs <;> norm_num
      have h3 : ∑ A ∈ F, sgn x A = 2 * (#{A ∈ F | x ∈ A} : ℝ) - #F := by
        simp only [e, sum_sub_distrib, ← mul_sum, sum_boole]; simp
      rw [h3, h.freq_eq hall hx, card_depends (h.depends hall)]; ring
  rw [nscore, h1, ← sub_div, ← add_sum_erase _ _ hp, add_sub_cancel_left,
    sum_congr rfl fun x hx => h2 x (mem_of_mem_erase hx), sum_neg_distrib, ← mul_sum, hpw,
    neg_div, neg_div, mul_div_mul_left _ _ (by positivity)]
  push_cast; rfl

end

/-- **The theorem for separated families that contain the empty set.** -/
theorem full_of_separated (hU : UnionClosed F) (h0 : ∅ ∈ F) (hh : Half F) (hs : Separated F)
    (hd : 1 / 16 ≤ density F) : F = univ := by
  obtain ⟨W, O, h⟩ := exists_setup hU h0 hh
  rcases W.eq_empty_or_nonempty with rfl | hne
  · refine eq_univ_iff_forall.2 fun A => ?_
    have := union_mem_of hU h0 A (fun x => {x}) fun x _ => h.single_of_empty hs x
    rwa [biUnion_singleton_eq_self] at this
  exfalso
  have h7 := h.seven_le hs hne
  have hle1 : density (cyl F (univ \ W) ∅) ≤ 1 := by
    unfold density; rw [div_le_one (by positivity)]
    have := card_le_univ (cyl F (univ \ W) ∅)
    rw [Fintype.card_finset] at this; exact_mod_cast this
  rcases h.outer_density with hall | hpair
  · obtain ⟨f, T, b, s, v, p, ht, hf0, hp, hstar, hint⟩ := h.trace hne hle1
    have hint := hint hall
    rcases le_or_gt 14 #W with h14 | h14
    · have := ht.long le_rfl h14; linarith
    by_cases h13 : #W = 13
    · have := ht.thirteen le_rfl h13; linarith
    rcases le_or_gt 9 #W with h9 | h9
    · have := ht.unpaired hint le_rfl h9 (by omega); linarith
    -- seven or eight points
    set G := inside F W with hG
    have hsm := h.small hall hs
    have hhalf : ∀ x ∈ W, 2 * freq G x ≤ #G := fun x hx => h.half_small hall hx
    have hds := h.density_small hall
    rw [h.star_small hall hp] at hstar
    set S := ∑ x ∈ W.erase p, ((#G : ℤ) - 2 * freq G x) with hS
    have hterm : ∀ x ∈ W.erase p, 0 ≤ (#G : ℤ) - 2 * freq G x := fun x hx => by
      have := hhalf x (mem_of_mem_erase hx); omega
    have hcast : (∑ x ∈ W.erase p, (((#G : ℤ) - 2 * freq G x : ℤ) : ℝ)) = (S : ℝ) := by
      rw [hS]; push_cast; rfl
    rw [hcast] at hstar
    have hodd : ∀ r : ℕ, #G = 2 * r + 1 → ((#W - 1 : ℕ) : ℤ) ≤ S := fun r hr => by
      rw [hS, ← card_erase_of_mem hp, ← nsmul_one, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have := hterm x hx; omega
    have hS0 : 0 ≤ S := sum_nonneg hterm
    obtain hw | hw : #W = 7 ∨ #W = 8 := by omega
    · rw [hw] at ht hint hds hstar
      have key := ht.seven hint le_rfl
      rw [hf0, hds, hstar] at key
      rw [hds] at hd
      norm_num at key hd
      have k1 : 3 * (#G : ℤ) + 2 * S ≤ 28 := by
        have : 3 * (#G : ℝ) + 2 * S < 29 := by linarith
        have : 3 * (#G : ℤ) + 2 * S < 29 := by exact_mod_cast this
        omega
      have k2 : 8 ≤ #G := by
        have : (8 : ℝ) ≤ #G := by linarith
        exact_mod_cast this
      have k3 : #G = 8 := by
        by_contra hne8
        have : #G = 9 := by omega
        have := hodd 4 (by omega)
        rw [hw] at this; push_cast at this; omega
      exact hsm.no_eight hw k3 hhalf
    · rw [hw] at ht hint hds hstar
      have key := ht.eight hint le_rfl
      rw [hf0, hds, hstar] at key
      rw [hds] at hd
      norm_num at key hd
      have k1 : 3 * (#G : ℤ) + 2 * S ≤ 51 := by
        have : 3 * (#G : ℝ) + 2 * S < 52 := by linarith
        have : 3 * (#G : ℤ) + 2 * S < 52 := by exact_mod_cast this
        omega
      have k2 : 16 ≤ #G := by
        have : (16 : ℝ) ≤ #G := by linarith
        exact_mod_cast this
      have k3 : #G = 16 := by
        by_contra hne8
        have : #G = 17 := by omega
        have := hodd 8 (by omega)
        rw [hw] at this; push_cast at this; omega
      refine hsm.no_sixteen hw k3 hhalf hp fun x hx => ?_
      have h1 : (#G : ℤ) - 2 * freq G x ≤ S := single_le_sum hterm hx
      have h2 := hterm x hx
      change freq G x = 8
      omega
  · obtain ⟨f, T, b, s, v, p, ht, hf0, _⟩ := h.trace hne hpair
    rcases le_or_gt 14 #W with h14 | h14
    · have := ht.long (by norm_num) h14; linarith
    by_cases h13 : #W = 13
    · have := ht.thirteen (by norm_num) h13; linarith
    · have := ht.paired le_rfl h7 (by omega); linarith

end Sixteenth
