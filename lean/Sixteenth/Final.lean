import Sixteenth.Count
import Sixteenth.MainStatement

/-! Theorem 1 and Corollaries 2 and 3, from separated families to all families. -/

open Finset

set_option linter.unusedSectionVars false

namespace UnionClosedSixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

/-! ## The empty set -/

lemma full_of_separated (hne : F.Nonempty) (hU : UnionClosed F) (hh : AtMostHalf F)
    (hs : Sixteenth.Separated F) (hd : 1 / 16 ≤ Sixteenth.density F) : F = univ := by
  by_cases h0 : ∅ ∈ F
  · exact Sixteenth.full_of_separated hU h0 hh hs hd
  exfalso
  set F' := insert ∅ F with hF'
  have hcount : ∀ x, containing F' x = containing F x := fun x => by
    ext A; simp only [containing, hF', mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | h, hx⟩; exacts [absurd hx (notMem_empty x), ⟨h, hx⟩]
    · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩
  have hc : #F' = #F + 1 := card_insert_of_notMem h0
  have hfull : F' = univ := by
    refine Sixteenth.full_of_separated ?_ (mem_insert_self _ _) (fun x => ?_) ⟨fun x => ?_, ?_⟩ ?_
    · intro A hA B hB
      rcases mem_insert.1 hA with rfl | hA' <;> rcases mem_insert.1 hB with rfl | hB'
      · simp [hF']
      · rw [empty_union]; exact hB
      · rw [union_empty]; exact hA
      · exact mem_insert_of_mem (hU A hA' B hB')
    · have h1 := hh x
      change 2 * #(containing F' x) ≤ #F'
      rw [hcount, hc]; omega
    · obtain ⟨A, hA, hx⟩ := hs.used x; exact ⟨A, mem_insert_of_mem hA, hx⟩
    · intro x y h; exact hs.distinct x y fun A hA => h A (mem_insert_of_mem hA)
    · refine hd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [hc]; push_cast; linarith
  obtain ⟨A, hA⟩ := hne
  obtain ⟨x, _⟩ : A.Nonempty := ne_empty_iff_nonempty.1 fun h => h0 (h ▸ hA)
  -- in the whole cube `x` lies in half of the sets
  have h1 : #(univ.filter fun A : Finset α => x ∉ A) ≤ #(containing F' x) := by
    refine card_le_card_of_injOn (fun A => insert x A) (fun A _ => ?_) fun A hA B hB he => ?_
    · rw [hfull]; simp [containing]
    · have hA := (mem_filter.1 (mem_coe.1 hA)).2
      have hB := (mem_filter.1 (mem_coe.1 hB)).2
      rw [← erase_insert hA, ← erase_insert hB]; exact congrArg (fun s => s.erase x) he
  have h2 := card_filter_add_card_filter_not (s := F') (fun A => x ∈ A)
  have h3 : #(filter (fun A => x ∉ A) F') = #(univ.filter fun A : Finset α => x ∉ A) := by
    rw [hfull]
  have h4 := hh x
  rw [h3] at h2
  rw [hcount] at h1
  have h5 : #(filter (fun A => x ∈ A) F') = #(containing F x) := by rw [← hcount]; rfl
  rw [h5] at h2
  omega

/-! ## Identifying points -/

/-- The distinct nonempty columns, as a type. -/
abbrev Column (F : Finset (Finset α)) : Type _ :=
  {C // C ∈ ({C ∈ univ.image (containing F) | C.Nonempty} : Finset (Finset (Finset α)))}

/-- The columns through a member. -/
def shadow (F : Finset (Finset α)) (A : Finset α) : Finset (Column F) := {c | A ∈ c.1}

lemma column_spec (c : Column F) : ∃ x, containing F x = c.1 ∧ c.1.Nonempty := by
  obtain ⟨h1, h2⟩ := mem_filter.1 c.2
  obtain ⟨x, _, hx⟩ := mem_image.1 h1
  exact ⟨x, hx, h2⟩

lemma mem_containing {A : Finset α} {x : α} : A ∈ containing F x ↔ A ∈ F ∧ x ∈ A := by
  simp [containing]

/-- The column of a point of a member. -/
def columnOf {A : Finset α} {x : α} (hA : A ∈ F) (hx : x ∈ A) : Column F :=
  ⟨containing F x, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x), A, mem_containing.2 ⟨hA, hx⟩⟩⟩

lemma mem_shadow {A : Finset α} {c : Column F} : A ∈ c.1 ↔ c ∈ shadow F A := by simp [shadow]

lemma shadow_injOn : Set.InjOn (shadow F) (F : Set (Finset α)) := by
  have key : ∀ A ∈ F, ∀ B ∈ F, shadow F A = shadow F B → A ⊆ B := fun A hA B _ h x hx => by
    have h1 : columnOf hA hx ∈ shadow F A := mem_shadow.1 (mem_containing.2 ⟨hA, hx⟩)
    rw [h] at h1
    exact (mem_containing.1 (mem_shadow.2 h1)).2
  exact fun A hA B hB h => subset_antisymm (key A hA B hB h) (key B hB A hA h.symm)

lemma shadow_union (hU : UnionClosed F) {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) :
    shadow F (A ∪ B) = shadow F A ∪ shadow F B := by
  ext c
  obtain ⟨x, hx, _⟩ := column_spec c
  rw [mem_union, ← mem_shadow, ← mem_shadow, ← mem_shadow, ← hx, mem_containing, mem_containing,
    mem_containing, mem_union]
  have := hU A hA B hB
  tauto

lemma column_card (c : Column F) : #{D ∈ F.image (shadow F) | c ∈ D} = #c.1 := by
  obtain ⟨x, hx, _⟩ := column_spec c
  have hsub : c.1 ⊆ F := by rw [← hx]; exact filter_subset _ _
  have : {D ∈ F.image (shadow F) | c ∈ D} = c.1.image (shadow F) := by
    ext D
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, _, rfl⟩, h⟩; exact ⟨A, mem_shadow.2 h, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨⟨A, hsub hA, rfl⟩, mem_shadow.1 hA⟩
  rw [this, card_image_of_injOn (shadow_injOn.mono (coe_subset.2 hsub))]

lemma shadow_full (hne : F.Nonempty) (hU : UnionClosed F) (hh : AtMostHalf F)
    (hd : (2 : ℝ) ^ distinctPoints F / 16 ≤ #F) : F.image (shadow F) = univ := by
  refine full_of_separated (hne.image _) ?_ (fun c => ?_) ⟨fun c => ?_, fun c d h => ?_⟩ ?_
  · intro D hD E hE
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hE
    rw [← shadow_union hU hA hB]; exact mem_image_of_mem _ (hU A hA B hB)
  · change 2 * #{D ∈ F.image (shadow F) | c ∈ D} ≤ _
    rw [column_card, card_image_of_injOn shadow_injOn]
    obtain ⟨x, hx, _⟩ := column_spec c
    rw [← hx]; exact hh x
  · obtain ⟨x, hx, A, hA⟩ := column_spec c
    have hAF : A ∈ F := by rw [← hx] at hA; exact (mem_containing.1 hA).1
    exact ⟨shadow F A, mem_image_of_mem _ hAF, mem_shadow.1 hA⟩
  · refine Subtype.ext (Finset.ext fun A => ?_)
    obtain ⟨x, hx, _⟩ := column_spec c
    obtain ⟨y, hy, _⟩ := column_spec d
    constructor
    · intro hA
      have hAF : A ∈ F := by rw [← hx] at hA; exact (mem_containing.1 hA).1
      exact mem_shadow.2 ((h _ (mem_image_of_mem _ hAF)).1 (mem_shadow.1 hA))
    · intro hA
      have hAF : A ∈ F := by rw [← hy] at hA; exact (mem_containing.1 hA).1
      exact mem_shadow.2 ((h _ (mem_image_of_mem _ hAF)).2 (mem_shadow.1 hA))
  · unfold Sixteenth.density
    rw [card_image_of_injOn shadow_injOn, le_div_iff₀ (by positivity), Fintype.card_coe]
    unfold distinctPoints at hd; linarith

/-- The points with a given column. -/
def block (c : Column F) : Finset α := {x | containing F x = c.1}

lemma mem_block {c : Column F} {x : α} : x ∈ block c ↔ containing F x = c.1 := by simp [block]

lemma member_eq {A : Finset α} (hA : A ∈ F) : A = (shadow F A).biUnion block := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    exact ⟨columnOf hA hx, mem_shadow.1 (mem_containing.2 ⟨hA, hx⟩), mem_block.2 rfl⟩
  · rintro ⟨c, hc, hx⟩
    have := mem_shadow.2 hc
    rw [← mem_block.1 hx] at this
    exact (mem_containing.1 this).2

/-- **Theorem 1.** -/
theorem theorem1 : Theorem1 α := fun F hne hU hh hd => by
  have hfull := shadow_full hne hU hh hd
  refine ⟨univ.image (block (F := F)), ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩, ?_⟩
  · obtain ⟨c, _, rfl⟩ := mem_image.1 hX
    obtain ⟨x, hx, _⟩ := column_spec c
    exact ⟨x, mem_block.2 hx⟩
  · obtain ⟨c, _, rfl⟩ := mem_image.1 hX
    obtain ⟨d, _, rfl⟩ := mem_image.1 hY
    refine disjoint_left.2 fun x hx hy => hXY ?_
    rw [Subtype.ext ((mem_block.1 hx).symm.trans (mem_block.1 hy))]
  · ext A
    constructor
    · intro hA
      refine mem_image.2 ⟨(shadow F A).image block, mem_powerset.2 (image_subset_image
        (subset_univ _)), ?_⟩
      rw [image_biUnion]; exact (member_eq hA).symm
    · intro hA
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hA
      have hQ := mem_powerset.1 hQ
      have : ({c | block c ∈ Q} : Finset (Column F)) ∈ F.image (shadow F) := by
        rw [hfull]; exact mem_univ _
      obtain ⟨A, hA, hs⟩ := mem_image.1 this
      have h1 := member_eq hA
      rw [hs] at h1
      have h2 : Q.biUnion id = ({c | block c ∈ Q} : Finset (Column F)).biUnion block := by
        ext x
        simp only [mem_biUnion, id, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨X, hX, hx⟩
          obtain ⟨c, _, rfl⟩ := mem_image.1 (hQ hX)
          exact ⟨c, hX, hx⟩
        · rintro ⟨c, hc, hx⟩; exact ⟨block c, hc, hx⟩
      rw [h2, ← h1]; exact hA

/-! ## Block families -/

section
variable {P : Finset (Finset α)}

lemma mem_unionsOf {A : Finset α} : A ∈ unionsOf P ↔ ∃ Q ⊆ P, Q.biUnion id = A := by
  simp [unionsOf]

lemma block_subset_iff (hP : IsBlocks P) {Q : Finset (Finset α)} (hQ : Q ⊆ P) {X : Finset α}
    (hX : X ∈ P) : X ∈ Q ↔ X ⊆ Q.biUnion id := by
  refine ⟨fun h => subset_biUnion_of_mem id h, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hP.1 X hX
  obtain ⟨Y, hY, hxY⟩ := mem_biUnion.1 (h hx)
  by_cases hXY : X = Y
  · rwa [hXY]
  · exact absurd hxY (disjoint_left.1 (hP.2 X hX Y (hQ hY) hXY) hx)

lemma card_unionsOf (hP : IsBlocks P) : #(unionsOf P) = 2 ^ #P := by
  rw [unionsOf, card_image_of_injOn, card_powerset]
  intro Q hQ R hR h
  have hQ := mem_powerset.1 (mem_coe.1 hQ)
  have hR := mem_powerset.1 (mem_coe.1 hR)
  have h : Q.biUnion id = R.biUnion id := h
  ext X
  constructor
  · intro hX; rw [block_subset_iff hP hR (hQ hX), ← h]; exact (block_subset_iff hP hQ (hQ hX)).1 hX
  · intro hX; rw [block_subset_iff hP hQ (hR hX), h]; exact (block_subset_iff hP hR (hR hX)).1 hX

lemma unionsOf_nonempty : (unionsOf P).Nonempty :=
  ⟨∅, mem_unionsOf.2 ⟨∅, empty_subset P, by simp⟩⟩

lemma unionsOf_unionClosed : UnionClosed (unionsOf P) := fun A hA B hB => by
  obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
  obtain ⟨R, hR, rfl⟩ := mem_unionsOf.1 hB
  exact mem_unionsOf.2 ⟨Q ∪ R, union_subset hQ hR, by rw [union_biUnion]⟩

/-- A point of a block lies in exactly half of the members. -/
lemma block_half (hP : IsBlocks P) {X : Finset α} (hX : X ∈ P) {x : α} (hx : x ∈ X) :
    2 * #(containing (unionsOf P) x) = #(unionsOf P) := by
  have hiff : ∀ Q ⊆ P, (x ∈ Q.biUnion id ↔ X ∈ Q) := fun Q hQ => by
    refine ⟨fun h => ?_, fun h => mem_biUnion.2 ⟨X, h, hx⟩⟩
    obtain ⟨Y, hY, hxY⟩ := mem_biUnion.1 h
    by_cases hXY : X = Y
    · rwa [hXY]
    · exact absurd hxY (disjoint_left.1 (hP.2 X hX Y (hQ hY) hXY) hx)
  have h1 := card_filter_add_card_filter_not (s := unionsOf P) (fun A => x ∈ A)
  have h2 : #{A ∈ unionsOf P | x ∈ A} = #{A ∈ unionsOf P | x ∉ A} := by
    refine card_nbij' (fun A => A \ X) (fun A => A ∪ X) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA, hxA⟩ := mem_filter.1 (mem_coe.1 hA)
      obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
      refine mem_coe.2 (mem_filter.2 ⟨mem_unionsOf.2 ⟨Q.erase X, (erase_subset X Q).trans hQ, ?_⟩,
        fun h => (mem_sdiff.1 h).2 hx⟩)
      ext a
      simp only [mem_biUnion, mem_erase, id, mem_sdiff]
      constructor
      · rintro ⟨Y, ⟨hYX, hY⟩, ha⟩
        exact ⟨⟨Y, hY, ha⟩, disjoint_left.1 (hP.2 Y (hQ hY) X hX hYX) ha⟩
      · rintro ⟨⟨Y, hY, ha⟩, haX⟩
        exact ⟨Y, ⟨by rintro rfl; exact haX ha, hY⟩, ha⟩
    · intro A hA
      obtain ⟨hA, _⟩ := mem_filter.1 (mem_coe.1 hA)
      refine mem_coe.2 (mem_filter.2 ⟨unionsOf_unionClosed A hA X
        (mem_unionsOf.2 ⟨{X}, singleton_subset_iff.2 hX, by simp⟩), mem_union_right _ hx⟩)
    · intro A hA
      obtain ⟨hA, hxA⟩ := mem_filter.1 (mem_coe.1 hA)
      obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
      exact sdiff_union_of_subset (subset_biUnion_of_mem id ((hiff Q hQ).1 hxA))
    · intro A hA
      obtain ⟨hA, hxA⟩ := mem_filter.1 (mem_coe.1 hA)
      obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
      refine union_sdiff_cancel_right (disjoint_left.2 fun a ha haX => ?_)
      obtain ⟨Y, hY, haY⟩ := mem_biUnion.1 ha
      have hXQ : X ∉ Q := fun h => hxA ((hiff Q hQ).2 h)
      exact disjoint_left.1 (hP.2 Y (hQ hY) X hX (by rintro rfl; exact hXQ hY)) haY haX
  have h3 : #(containing (unionsOf P) x) = #{A ∈ unionsOf P | x ∈ A} := rfl
  omega

lemma unionsOf_atMostHalf (hP : IsBlocks P) : AtMostHalf (unionsOf P) := fun x => by
  by_cases h : ∃ X ∈ P, x ∈ X
  · obtain ⟨X, hX, hx⟩ := h; exact (block_half hP hX hx).le
  · have : containing (unionsOf P) x = ∅ := filter_eq_empty_iff.2 fun A hA hx => by
      obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
      obtain ⟨Y, hY, hxY⟩ := mem_biUnion.1 hx
      exact h ⟨Y, hQ hY, hxY⟩
    rw [this]; simp

lemma blocks_card_le (hP : IsBlocks P) : #P ≤ Fintype.card α := by
  have h1 : ∑ X ∈ P, #(id X) = #(P.biUnion id) :=
    (card_biUnion fun X hX Y hY hXY => hP.2 X hX Y hY hXY).symm
  have h2 : ∑ _X ∈ P, 1 ≤ ∑ X ∈ P, #(id X) := sum_le_sum fun X hX => card_pos.2 (hP.1 X hX)
  have h3 := card_le_univ (P.biUnion id)
  simp only [sum_const, smul_eq_mul, mul_one] at h2
  omega

lemma distinctPoints_le : distinctPoints F ≤ Fintype.card α :=
  (card_filter_le _ _).trans (card_image_le.trans (card_univ (α := α)).le)

/-- Theorem 1 in terms of the density. -/
lemma blocks_of_density (hne : F.Nonempty) (hU : UnionClosed F) (hh : AtMostHalf F)
    (hd : (1 : ℝ) / 16 ≤ #F / 2 ^ Fintype.card α) : ∃ P, IsBlocks P ∧ F = unionsOf P := by
  refine theorem1 F hne hU hh ?_
  rw [le_div_iff₀ (by positivity)] at hd
  have : (2 : ℝ) ^ distinctPoints F ≤ 2 ^ Fintype.card α :=
    pow_le_pow_right₀ (by norm_num) distinctPoints_le
  linarith

lemma density_unionsOf (hP : IsBlocks P) :
    (#(unionsOf P) : ℝ) / 2 ^ Fintype.card α = 1 / 2 ^ (Fintype.card α - #P) := by
  have h := blocks_card_le hP
  have : (2 : ℝ) ^ Fintype.card α = 2 ^ (Fintype.card α - #P) * 2 ^ #P := by
    rw [← pow_add]; congr 1; omega
  rw [card_unionsOf hP, this]; push_cast; field_simp

end

/-- **Corollary 2.** -/
theorem corollary2 : Corollary2 α := fun F => by
  have h16 : (1 : ℝ) / 16 = 1 / 2 ^ 4 := by norm_num
  refine ⟨⟨fun ⟨hne, hU, hh, hd⟩ => ?_, ?_⟩, ⟨fun ⟨hne, hU, hh, hd⟩ => ?_, ?_⟩⟩
  · obtain ⟨P, hP, rfl⟩ := blocks_of_density hne hU hh hd
    refine ⟨P, hP, rfl, ?_⟩
    rw [density_unionsOf hP, h16, one_div_le_one_div (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num)] at hd
    omega
  · rintro ⟨P, hP, rfl, hc⟩
    refine ⟨unionsOf_nonempty, unionsOf_unionClosed, unionsOf_atMostHalf hP, ?_⟩
    rw [density_unionsOf hP, h16, one_div_le_one_div (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num)]
    omega
  · obtain ⟨P, hP, rfl⟩ := blocks_of_density hne hU hh hd.ge
    refine ⟨P, hP, rfl, ?_⟩
    have hle := blocks_card_le hP
    rw [density_unionsOf hP, h16] at hd
    have h1 : (2 : ℝ) ^ (Fintype.card α - #P) = 2 ^ 4 := by
      have := congrArg (fun x : ℝ => 1 / x) hd; simpa using this
    have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h1
    omega
  · rintro ⟨P, hP, rfl, hc⟩
    refine ⟨unionsOf_nonempty, unionsOf_unionClosed, unionsOf_atMostHalf hP, ?_⟩
    rw [density_unionsOf hP, h16, hc, Nat.add_sub_cancel_left]

/-- **Corollary 3.** -/
theorem corollary3 : Corollary3 α := fun F hU hd => by
  have hne : F.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; norm_num at hd
  refine ⟨fun ⟨A, hA, hAne⟩ => ?_, fun hused hinj hfull => ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨P, hP, rfl⟩ := blocks_of_density hne hU (fun x => (hcon x).le) hd
    obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
    have := block_half hP (hQ hX) hxX
    have := hcon x
    omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨P, hP, rfl⟩ := blocks_of_density hne hU hcon hd
    have hblock : ∀ x, ∃ X ∈ P, x ∈ X := fun x => by
      obtain ⟨A, hA⟩ := hused x
      obtain ⟨hA, hx⟩ := mem_containing.1 hA
      obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
      obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
      exact ⟨X, hQ hX, hxX⟩
    have hsub : ∀ X ∈ P, ∀ x ∈ X, ∀ y ∈ X, ∀ A ∈ unionsOf P, x ∈ A → y ∈ A :=
      fun X hX x hx y hy A hA hxA => by
        obtain ⟨Q, hQ, rfl⟩ := mem_unionsOf.1 hA
        obtain ⟨Y, hY, hxY⟩ := mem_biUnion.1 hxA
        by_cases hXY : X = Y
        · exact mem_biUnion.2 ⟨Y, hY, hXY ▸ hy⟩
        · exact absurd hxY (disjoint_left.1 (hP.2 X hX Y (hQ hY) hXY) hx)
    have hsingle : ∀ x, {x} ∈ P := fun x => by
      obtain ⟨X, hX, hx⟩ := hblock x
      have : X = {x} := by
        refine subset_antisymm (fun y hy => mem_singleton.2 ?_) (singleton_subset_iff.2 hx)
        refine hinj (Finset.ext fun A => ?_)
        rw [mem_containing, mem_containing]
        exact and_congr_right fun hA => ⟨hsub X hX y hy x hx A hA, hsub X hX x hx y hy A hA⟩
      rwa [this] at hX
    refine hfull (eq_univ_iff_forall.2 fun A => mem_unionsOf.2 ⟨A.image fun x => {x}, ?_, ?_⟩)
    · intro X hX; obtain ⟨x, _, rfl⟩ := mem_image.1 hX; exact hsingle x
    · ext a; simp

end UnionClosedSixteenth
