import Mathlib
import Sixteenth.Statement

/-! Cores, fibres and the count of residues in the proof of Proposition 7. -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {B : Finset (Finset α)}

lemma mem_up {y : Finset α} : y ∈ up B ↔ ∃ X ∈ B, X ⊆ y := by simp [up]

lemma up_mono {y z : Finset α} (hy : y ∈ up B) (h : y ⊆ z) : z ∈ up B := by
  obtain ⟨X, hX, hXy⟩ := mem_up.1 hy
  exact mem_up.2 ⟨X, hX, hXy.trans h⟩

lemma subset_up : B ⊆ up B := fun X hX => mem_up.2 ⟨X, hX, subset_rfl⟩

lemma core_subset (B : Finset (Finset α)) (y : Finset α) : core B y ⊆ y :=
  Finset.sup_le fun _ hX => (mem_filter.1 hX).2

lemma le_core {X y : Finset α} (hX : X ∈ B) (h : X ⊆ y) : X ⊆ core B y :=
  Finset.le_sup (f := id) (mem_filter.2 ⟨hX, h⟩)

lemma core_mem (hB : UnionClosed B) {y : Finset α} (hy : y ∈ up B) : core B y ∈ B := by
  obtain ⟨X, hX, hXy⟩ := mem_up.1 hy
  have key : ∀ s : Finset (Finset α), s.Nonempty → s ⊆ B → s.sup id ∈ B := fun s hs => by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => intro h; simpa using h
    | cons a s ha hs ih =>
      intro h
      rw [sup_cons]
      exact hB _ (h (mem_cons_self a s)) _ (ih fun b hb => h (mem_cons_of_mem hb))
  exact key _ ⟨X, mem_filter.2 ⟨hX, hXy⟩⟩ (filter_subset _ _)

lemma core_mono {y z : Finset α} (h : y ⊆ z) : core B y ⊆ core B z :=
  Finset.sup_le fun _ hX => le_core (mem_filter.1 hX).1 ((mem_filter.1 hX).2.trans h)

lemma core_eq {X y : Finset α} (hX : X ∈ B) (hXy : X ⊆ y) (h : ∀ A ∈ B, A ⊆ y → A ⊆ X) :
    core B y = X :=
  subset_antisymm (Finset.sup_le fun A hA => h A (mem_filter.1 hA).1 (mem_filter.1 hA).2)
    (le_core hX hXy)

lemma mem_fibre {X Z : Finset α} : Z ∈ fibre B X ↔ Disjoint Z X ∧ core B (X ∪ Z) = X := by
  simp [fibre]

/-- For `X ∈ B`, membership in the fibre in terms of the members of `B`. -/
lemma mem_fibre' {X Z : Finset α} (hX : X ∈ B) :
    Z ∈ fibre B X ↔ Disjoint Z X ∧ ∀ A ∈ B, A ⊆ X ∪ Z → A ⊆ X := by
  rw [mem_fibre]
  refine and_congr_right fun _ => ⟨fun h A hA hs => h ▸ le_core hA hs, fun h =>
    core_eq hX subset_union_left h⟩

lemma empty_mem_fibre {X : Finset α} (hX : X ∈ B) : ∅ ∈ fibre B X :=
  (mem_fibre' hX).2 ⟨disjoint_empty_left _, fun _ _ h => by simpa using h⟩

lemma fibreSize_pos {X : Finset α} (hX : X ∈ B) : 0 < fibreSize B X :=
  card_pos.2 ⟨∅, empty_mem_fibre hX⟩

lemma fibreSize_le (X : Finset α) : fibreSize B X ≤ 2 ^ Fintype.card α := by
  rw [← Fintype.card_finset]; exact card_le_univ _

lemma fibre_anti {X Y : Finset α} (hX : X ∈ B) (hY : Y ∈ B) (h : X ⊆ Y) :
    fibre B Y ⊆ fibre B X := fun Z hZ => by
  obtain ⟨hd, hc⟩ := (mem_fibre' hY).1 hZ
  refine (mem_fibre' hX).2 ⟨hd.mono_right h, fun A hA hs a ha => ?_⟩
  have h1 : a ∈ Y := hc A hA (hs.trans (union_subset_union_left h)) ha
  rcases mem_union.1 (hs ha) with h2 | h2
  · exact h2
  · exact absurd h1 (disjoint_left.1 hd h2)

/-- Fibres are downsets. -/
lemma fibre_down {X Z Z' : Finset α} (hX : X ∈ B) (hZ : Z ∈ fibre B X) (h : Z' ⊆ Z) :
    Z' ∈ fibre B X := by
  obtain ⟨hd, hc⟩ := (mem_fibre' hX).1 hZ
  exact (mem_fibre' hX).2 ⟨hd.mono_left h, fun A hA hs => hc A hA
    (hs.trans (union_subset_union_right h))⟩

/-- Sum over the sets with a given core. -/
lemma sum_core {M : Type*} [AddCommMonoid M] {X : Finset α} (hX : X ∈ B) (F : Finset α → M) :
    ∑ y ∈ up B with core B y = X, F y = ∑ Z ∈ fibre B X, F (X ∪ Z) := by
  refine sum_nbij' (fun y => y \ X) (fun Z => X ∪ Z) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, h⟩ := mem_filter.1 hy
    have hs : X ⊆ y := h ▸ core_subset B y
    refine mem_fibre.2 ⟨sdiff_disjoint, ?_⟩
    rw [union_sdiff_of_subset hs, h]
  · intro Z hZ
    exact mem_filter.2 ⟨mem_up.2 ⟨X, hX, subset_union_left⟩, (mem_fibre.1 hZ).2⟩
  · intro y hy
    obtain ⟨_, h⟩ := mem_filter.1 hy
    exact union_sdiff_of_subset (h ▸ core_subset B y)
  · intro Z hZ
    exact union_sdiff_cancel_left (mem_fibre.1 hZ).1.symm
  · intro y hy
    obtain ⟨_, h⟩ := mem_filter.1 hy
    rw [union_sdiff_of_subset (h ▸ core_subset B y)]

/-- The fibres partition the upset. -/
lemma sum_up {M : Type*} [AddCommMonoid M] (hB : UnionClosed B) (F : Finset α → M) :
    ∑ y ∈ up B, F y = ∑ X ∈ B, ∑ y ∈ up B with core B y = X, F y :=
  (sum_fiberwise_of_maps_to (fun _ hy => core_mem hB hy) F).symm

lemma card_core {X : Finset α} (hX : X ∈ B) : #{y ∈ up B | core B y = X} = fibreSize B X := by
  rw [card_eq_sum_ones, sum_core hX, fibreSize, card_eq_sum_ones]

/-- A function of the core sums with multiplicity `M_X`. -/
lemma sum_up_core (hB : UnionClosed B) (φ : Finset α → ℝ) :
    ∑ y ∈ up B, φ (core B y) = ∑ X ∈ B, (fibreSize B X : ℝ) * φ X := by
  rw [sum_up hB]
  refine sum_congr rfl fun X hX => ?_
  rw [sum_congr rfl (g := fun _ => φ X) (fun y hy => by rw [(mem_filter.1 hy).2]), sum_const,
    card_core hX, nsmul_eq_mul]

/-- `M(y)`, the size of the fibre of `y`. -/
def size (B : Finset (Finset α)) (y : Finset α) : ℕ := fibreSize B (core B y)

lemma size_pos (hB : UnionClosed B) {y : Finset α} (hy : y ∈ up B) : 0 < size B y :=
  fibreSize_pos (core_mem hB hy)

lemma size_anti (hB : UnionClosed B) {y z : Finset α} (hy : y ∈ up B) (h : y ⊆ z) :
    size B z ≤ size B y :=
  card_le_card (fibre_anti (core_mem hB hy) (core_mem hB (up_mono hy h)) (core_mono h))

lemma mem_level {j : ℕ} {y : Finset α} : y ∈ level B j ↔ y ∈ up B ∧ size B y ≤ j := by
  simp [level, size]

lemma level_up (hB : UnionClosed B) {j : ℕ} {y z : Finset α} (hy : y ∈ level B j) (h : y ⊆ z) :
    z ∈ level B j := by
  obtain ⟨h1, h2⟩ := mem_level.1 hy
  exact mem_level.2 ⟨up_mono h1 h, (size_anti hB h1 h).trans h2⟩

/-- Case 1: if `i` does not enter the core, the core does not change. -/
lemma core_insert_of_notMem {y : Finset α} {i : α} (h : i ∉ core B (insert i y))
    (hB : UnionClosed B) (hy : y ∈ up B) : core B (insert i y) = core B y := by
  refine subset_antisymm (le_core (core_mem hB (up_mono hy (subset_insert i y))) fun a ha => ?_)
    (core_mono (subset_insert i y))
  rcases mem_insert.1 (core_subset B _ ha) with rfl | h'
  · exact absurd ha h
  · exact h'

/-- Case 2: if `i` enters the core and can be removed from it, the lower core is the rest. -/
lemma core_of_erase_mem {y : Finset α} {i : α} (hi : i ∉ y)
    (h : (core B (insert i y)).erase i ∈ B) : core B y = (core B (insert i y)).erase i := by
  refine subset_antisymm (fun a ha => mem_erase.2 ⟨?_, core_mono (subset_insert i y) ha⟩)
    (le_core h fun a ha => ?_)
  · rintro rfl; exact hi (core_subset B y ha)
  · obtain ⟨h1, h2⟩ := mem_erase.1 ha
    exact (mem_insert.1 (core_subset B _ h2)).resolve_left h1

set_option maxHeartbeats 1000000 in
/-- Case 3: the residues. Here `X`, `Y` are the cores of `y` and `y + i`. -/
lemma residues (hB : UnionClosed B) {y : Finset α} {i : α} (hy : y ∈ up B) (hi : i ∉ y)
    (hiY : i ∈ core B (insert i y)) :
    (2 ^ #(core B (insert i y) \ insert i (core B y)) + 1
        - if insert i (core B y) ∈ B then 1 else 0) * size B (insert i y) ≤ size B y := by
  set X := core B y with hX
  set Y := core B (insert i y) with hY
  have hXB : X ∈ B := core_mem hB hy
  have hYB : Y ∈ B := core_mem hB (up_mono hy (subset_insert i y))
  have hXy : X ⊆ y := core_subset B y
  have hYy : Y ⊆ insert i y := core_subset B _
  have hXY : X ⊆ Y := core_mono (subset_insert i y)
  have hiX : i ∉ X := fun h => hi (hXy h)
  set D := Y \ insert i X with hD
  have hDm : ∀ a ∈ D, a ∈ Y ∧ a ≠ i ∧ a ∉ X := fun a ha => by
    have := mem_sdiff.1 ha
    simp only [mem_insert, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
  -- a member of `B` inside `X ∪ Z ∪ D` and without `i` lies in `X`
  have key : ∀ Z ∈ fibre B Y, ∀ A ∈ B, A ⊆ Y ∪ Z → i ∉ A → A ⊆ X := fun Z hZ A hA hs hiA => by
    have h1 : A ⊆ Y := ((mem_fibre' hYB).1 hZ).2 A hA hs
    exact le_core hA fun a ha => (mem_insert.1 (hYy (h1 ha))).resolve_left
      (by rintro rfl; exact hiA ha)
  have hdZ : ∀ Z ∈ fibre B Y, ∀ a ∈ Z, a ∉ Y := fun Z hZ a ha =>
    disjoint_left.1 ((mem_fibre' hYB).1 hZ).1 ha
  let F : Finset α × Finset α → Finset α := fun q => q.1 ∪ q.2
  set P := fibre B Y ×ˢ D.powerset with hP
  have hF : ∀ q ∈ P, F q ∈ fibre B X ∧ i ∉ F q := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    have h2 := mem_powerset.1 h2
    have hiF : i ∉ F q := by
      simp only [F, mem_union, not_or]
      exact ⟨fun h => hdZ _ h1 i h hiY, fun h => (hDm i (h2 h)).2.1 rfl⟩
    refine ⟨(mem_fibre' hXB).2 ⟨disjoint_left.2 fun a ha haX => ?_, fun A hA hs => ?_⟩, hiF⟩
    · rcases mem_union.1 ha with h | h
      · exact hdZ _ h1 a h (hXY haX)
      · exact (hDm a (h2 h)).2.2 haX
    · refine key _ h1 A hA (fun a ha => ?_) fun h => ?_
      · rcases mem_union.1 (hs ha) with h | h
        · exact mem_union_left _ (hXY h)
        · rcases mem_union.1 h with h | h
          · exact mem_union_right _ h
          · exact mem_union_left _ (hDm a (h2 h)).1
      · rcases mem_union.1 (hs h) with h | h
        · exact hiX h
        · exact hiF h
  have hinj : Set.InjOn F P := fun q hq r hr h => by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h1', h2'⟩ := mem_product.1 hr
    have h2 := mem_powerset.1 h2
    have h2' := mem_powerset.1 h2'
    have k : ∀ a, (a ∈ q.1 ∨ a ∈ q.2) ↔ (a ∈ r.1 ∨ a ∈ r.2) := fun a => by
      simpa [F] using Finset.ext_iff.1 h a
    refine Prod.ext ?_ ?_ <;> ext a <;> have k := k a <;> have a1 := hdZ _ h1 a <;>
      have a2 := hdZ _ h1' a <;> have a3 := fun h => (hDm a (h2 h)).1 <;>
      have a4 := fun h => (hDm a (h2' h)).1 <;> tauto
  have hcardP : #(P.image F) = 2 ^ #D * size B (insert i y) := by
    rw [card_image_of_injOn hinj, hP, card_product, card_powerset, mul_comm]; rfl
  split_ifs with hiXB
  · rw [Nat.add_sub_cancel, ← hcardP]
    exact card_le_card fun v hv => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv; exact (hF q hq).1
  · set Q := (fibre B Y).image (insert i) with hQ
    have hG : ∀ v ∈ Q, v ∈ fibre B X ∧ i ∈ v := fun v hv => by
      obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hv
      refine ⟨(mem_fibre' hXB).2 ⟨disjoint_left.2 fun a ha haX => ?_, fun A hA hs => ?_⟩,
        mem_insert_self _ _⟩
      · rcases mem_insert.1 ha with rfl | h
        · exact hiX haX
        · exact hdZ _ hZ a h (hXY haX)
      · have hs' : A ⊆ Y ∪ Z := fun a ha => by
          rcases mem_union.1 (hs ha) with h | h
          · exact mem_union_left _ (hXY h)
          · rcases mem_insert.1 h with rfl | h
            · exact mem_union_left _ hiY
            · exact mem_union_right _ h
        refine key _ hZ A hA hs' fun hiA => hiXB ?_
        have h1 : A ⊆ Y := ((mem_fibre' hYB).1 hZ).2 A hA hs'
        have h2 : A ∪ X = insert i X := by
          refine subset_antisymm (union_subset (fun a ha => ?_) (subset_insert _ _))
            (insert_subset (mem_union_left _ hiA) subset_union_right)
          rcases mem_union.1 (hs ha) with h | h
          · exact mem_insert_of_mem h
          · rcases mem_insert.1 h with rfl | h
            · exact mem_insert_self _ _
            · exact absurd (h1 ha) (hdZ _ hZ a h)
        rw [← h2]; exact hB A hA X hXB
    have hcardQ : #Q = size B (insert i y) := by
      refine card_image_of_injOn fun Z hZ Z' hZ' h => ?_
      have h1 : i ∉ Z := fun h => hdZ _ hZ i h hiY
      have h2 : i ∉ Z' := fun h => hdZ _ hZ' i h hiY
      rw [← erase_insert h1, ← erase_insert h2]; exact congrArg (fun s => s.erase i) h
    have hdisj : Disjoint (P.image F) Q := disjoint_left.2 fun v hv hv' => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact (hF q hq).2 (hG _ hv').2
    calc (2 ^ #D + 1 - 0) * size B (insert i y) = #(P.image F ∪ Q) := by
          rw [card_union_of_disjoint hdisj, hcardP, hcardQ]; simp [add_mul]
      _ ≤ size B y := card_le_card fun v hv => by
          rcases mem_union.1 hv with hv | hv
          · obtain ⟨q, hq, rfl⟩ := mem_image.1 hv; exact (hF q hq).1
          · exact (hG v hv).1

end Sixteenth
