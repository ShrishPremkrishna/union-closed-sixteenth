import Sixteenth.Cylinder

/-!
# Families without small members (Section 5)

`Setup F W O` records the situation after the reduction. `O` is a collection of disjoint members
with one or two points, `W` is the set of all other points, and each nonempty member inside `W`
has at least three points. One-point members need no separate treatment.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

/-- Every point lies in at most half of the members. -/
def Half (F : Finset (Finset α)) : Prop := ∀ x, 2 * #{A ∈ F | x ∈ A} ≤ #F

lemma half_sum (h : Half F) (x : α) : ∑ A ∈ F, sgn x A ≤ 0 := by
  have h1 : ∑ A ∈ F, sgn x A = 2 * (#{A ∈ F | x ∈ A} : ℝ) - #F := by
    have e : ∀ A, sgn x A = 2 * (if x ∈ A then (1 : ℝ) else 0) - 1 := fun A => by
      unfold sgn; split_ifs <;> norm_num
    simp only [e, sum_sub_distrib, ← mul_sum, sum_boole]; simp
  have h2 : 2 * (#{A ∈ F | x ∈ A} : ℝ) ≤ #F := by exact_mod_cast h x
  rw [h1]; linarith

section
variable {x y : α}

/-- Lemma 11 (i), as a statement about counts. Here `x = y` is allowed. -/
lemma pair_card_le (hh : Half F) :
    #{A ∈ F | x ∈ A ∧ y ∈ A} ≤ #{A ∈ F | x ∉ A ∧ y ∉ A} := by
  have h1 := hh x
  have h2 := hh y
  have h3 := card_union_add_card_inter {A ∈ F | x ∈ A} {A ∈ F | y ∈ A}
  rw [← filter_or, ← filter_and] at h3
  have h4 := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A ∨ y ∈ A)
  simp only [not_or] at h4
  omega

/-- Adjoining `{x, y}` is a bijection from the members that avoid both points to those that
contain both. -/
lemma pair_image (hU : UnionClosed F) (hh : Half F) (hxy : {x, y} ∈ F) :
    ({A ∈ F | x ∉ A ∧ y ∉ A}).image (· ∪ {x, y}) = {A ∈ F | x ∈ A ∧ y ∈ A} := by
  refine eq_of_subset_of_card_le (fun A hA => ?_) ?_
  · obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    exact mem_filter.2 ⟨hU _ (mem_filter.1 hB).1 _ hxy, by simp, by simp⟩
  · rw [card_image_of_injOn]
    · exact pair_card_le hh
    · intro A hA B hB h
      have h : A ∪ {x, y} = B ∪ {x, y} := h
      obtain ⟨_, h1, h2⟩ := mem_filter.1 (mem_coe.1 hA)
      obtain ⟨_, h3, h4⟩ := mem_filter.1 (mem_coe.1 hB)
      ext a
      have := Finset.ext_iff.1 h a
      simp only [mem_union, mem_insert, mem_singleton] at this
      by_cases hx : a = x
      · subst hx; tauto
      · by_cases hy : a = y
        · subst hy; tauto
        · tauto

/-- Lemma 11 (i). -/
lemma clear_pair (hU : UnionClosed F) (hh : Half F) (hxy : {x, y} ∈ F) {A : Finset α}
    (hA : A ∈ F) : A \ {x, y} ∈ F := by
  have h1 : A ∪ {x, y} ∈ ({A ∈ F | x ∈ A ∧ y ∈ A} : Finset (Finset α)) :=
    mem_filter.2 ⟨hU _ hA _ hxy, by simp, by simp⟩
  rw [← pair_image hU hh hxy] at h1
  obtain ⟨B, hB, h2⟩ := mem_image.1 h1
  obtain ⟨hB, h3, h4⟩ := mem_filter.1 hB
  have : A \ {x, y} = B := by
    ext a
    have := Finset.ext_iff.1 h2 a
    simp only [mem_union, mem_insert, mem_singleton, mem_sdiff] at this ⊢
    by_cases hx : a = x
    · subst hx; tauto
    · by_cases hy : a = y
      · subst hy; tauto
      · tauto
  rw [this]; exact hB

end

structure Setup (F : Finset (Finset α)) (W : Finset α) (O : Finset (Finset α)) : Prop where
  union : UnionClosed F
  empty : ∅ ∈ F
  half : Half F
  mem : ∀ X ∈ O, X ∈ F
  shape : ∀ X ∈ O, ∃ x y, X = {x, y}
  disj : ∀ X ∈ O, ∀ Y ∈ O, X ≠ Y → Disjoint X Y
  cover : univ \ W = O.biUnion id
  big : ∀ A ∈ F, A ⊆ W → A ≠ ∅ → 3 ≤ #A

/-- A maximal collection of disjoint members with one or two points. -/
lemma exists_setup (hU : UnionClosed F) (h0 : ∅ ∈ F) (hh : Half F) :
    ∃ W O, Setup F W O := by
  let good : Finset (Finset α) → Prop := fun O =>
    (∀ X ∈ O, X ∈ F) ∧ (∀ X ∈ O, ∃ x y, X = ({x, y} : Finset α)) ∧
      ∀ X ∈ O, ∀ Y ∈ O, X ≠ Y → Disjoint X Y
  classical
  obtain ⟨O, hO, hmax⟩ := exists_max_image ({O : Finset (Finset α) | good O} : Finset _) card
    ⟨∅, by simp [good]⟩
  obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hO).2
  refine ⟨univ \ O.biUnion id, O, hU, h0, hh, h1, h2, h3,
    Finset.sdiff_sdiff_eq_self (subset_univ _), fun A hA hAW hne => ?_⟩
  by_contra hlt
  have hdis : ∀ X ∈ O, Disjoint A X := fun X hX => disjoint_left.2 fun a ha haX =>
    (mem_sdiff.1 (hAW ha)).2 (mem_biUnion.2 ⟨X, hX, haX⟩)
  have hAO : A ∉ O := fun h => hne (disjoint_self_iff_empty A |>.1 (hdis A h))
  have hshape : ∃ x y, A = ({x, y} : Finset α) := by
    have hpos : 0 < #A := card_pos.2 (ne_empty_iff_nonempty.1 hne)
    have : #A = 1 ∨ #A = 2 := by omega
    rcases this with h | h
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h; exact ⟨x, x, by simp⟩
    · obtain ⟨x, y, _, rfl⟩ := card_eq_two.1 h; exact ⟨x, y, rfl⟩
  have hg : good (insert A O) := by
    refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX Y hY hXY => ?_⟩
    · rcases mem_insert.1 hX with rfl | h
      exacts [hA, h1 X h]
    · rcases mem_insert.1 hX with rfl | h
      exacts [hshape, h2 X h]
    · rcases mem_insert.1 hX with rfl | h <;> rcases mem_insert.1 hY with rfl | h'
      · exact absurd rfl hXY
      · exact hdis Y h'
      · exact (hdis X h).symm
      · exact h3 X h Y h' hXY
  have := hmax _ (mem_filter.2 ⟨mem_univ _, hg⟩)
  rw [card_insert_of_notMem hAO] at this
  omega

section
variable {W : Finset α} {O : Finset (Finset α)}

/-- Remove any part of the collection from a member. -/
lemma Setup.clear_many (h : Setup F W O) (Q : Finset (Finset α)) (hQ : Q ⊆ O) :
    ∀ A ∈ F, A \ Q.biUnion id ∈ F := by
  induction Q using Finset.induction_on with
  | empty => intro A hA; simpa using hA
  | insert X Q _ ih =>
    intro A hA
    obtain ⟨x, y, rfl⟩ := h.shape X (hQ (mem_insert_self X Q))
    have h1 := ih ((subset_insert _ Q).trans hQ) A hA
    have h2 := clear_pair h.union h.half (h.mem _ (hQ (mem_insert_self _ Q))) h1
    have : A \ (insert {x, y} Q).biUnion id = (A \ Q.biUnion id) \ {x, y} := by
      rw [biUnion_insert]; ext a; simp only [mem_sdiff, mem_union, id]; tauto
    rw [this]; exact h2

lemma Setup.clear (h : Setup F W O) {A : Finset α} (hA : A ∈ F) : A ∩ W ∈ F := by
  have := h.clear_many O subset_rfl A hA
  rw [← h.cover] at this
  have e : A \ (univ \ W) = A ∩ W := by ext a; simp
  rwa [e] at this

/-- A point outside `W` has a member with at most one further point, also outside `W`. -/
lemma Setup.partner (h : Setup F W O) {x : α} (hx : x ∉ W) : ∃ y, y ∉ W ∧ {x, y} ∈ F := by
  have hx' : x ∈ O.biUnion id := by rw [← h.cover]; simp [hx]
  obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx'
  have hsub : ∀ a ∈ X, a ∉ W := fun a ha => by
    have : a ∈ univ \ W := by rw [h.cover]; exact mem_biUnion.2 ⟨X, hX, ha⟩
    exact (mem_sdiff.1 this).2
  obtain ⟨a, b, rfl⟩ := h.shape X hX
  have hF := h.mem _ hX
  have hxX : x ∈ ({a, b} : Finset α) := hxX
  rcases mem_insert.1 hxX with rfl | h1
  · exact ⟨b, hsub b (by simp), hF⟩
  · rw [mem_singleton] at h1; subst h1
    exact ⟨a, hsub a (by simp), by rwa [pair_comm]⟩

lemma union_mem_of (hU : UnionClosed F) (h0 : ∅ ∈ F) {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (g : ι → Finset α) (hg : ∀ i ∈ Q, g i ∈ F) : Q.biUnion g ∈ F := by
  induction Q using Finset.induction_on with
  | empty => simpa using h0
  | insert i Q _ ih =>
    rw [biUnion_insert]
    exact hU _ (hg i (mem_insert_self i Q)) _ (ih fun j hj => hg j (mem_insert_of_mem hj))

/-! ## The members disjoint from `W` -/

lemma mem_outer {A : Finset α} : A ∈ cyl F (univ \ W) ∅ ↔ A \ W ∈ F := by
  rw [mem_cyl_empty]
  have : A ∩ (univ \ W) = A \ W := by ext a; simp
  rw [this]

/-- They have total score zero. -/
lemma Setup.outer_score (h : Setup F W O) : nscore (cyl F (univ \ W) ∅) = 0 := by
  set G := cyl F (univ \ W) ∅ with hG
  have hW : ∀ i ∈ W, ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn i A = 0 := fun i hi =>
    sum_free fun A => insert_mem_cyl (by simp [hi])
  have hO : ∀ X ∈ O, ∑ i ∈ X, ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn i A = 0 := fun X hX => by
    obtain ⟨x, y, rfl⟩ := h.shape X hX
    have hsub : ∀ a ∈ ({x, y} : Finset α), a ∉ W := fun a ha => by
      have : a ∈ univ \ W := by rw [h.cover]; exact mem_biUnion.2 ⟨_, hX, ha⟩
      exact (mem_sdiff.1 this).2
    have hx := hsub x (by simp)
    have hy := hsub y (by simp)
    have hF := h.mem _ hX
    -- exchange the sets containing the pair with those avoiding it
    have hGc : ∀ A, A ∈ G → A \ {x, y} ∈ G := fun A hA => by
      rw [hG, mem_outer] at hA ⊢
      have : (A \ {x, y}) \ W = (A \ W) \ {x, y} := by ext a; simp only [mem_sdiff]; tauto
      rw [this]; exact clear_pair h.union h.half hF hA
    have hGa : ∀ A, A ∈ G → A ∪ {x, y} ∈ G := fun A hA => by
      rw [hG, mem_outer] at hA ⊢
      have : (A ∪ {x, y}) \ W = (A \ W) ∪ {x, y} := by
        ext a; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
        by_cases h1 : a = x
        · subst h1; tauto
        · by_cases h2 : a = y
          · subst h2; tauto
          · tauto
      rw [this]; exact h.union _ hA _ hF
    have hcard : #{A ∈ G | x ∈ A ∧ y ∈ A} = #{A ∈ G | x ∉ A ∧ y ∉ A} := by
      refine card_nbij' (fun A => A \ {x, y}) (fun A => A ∪ {x, y}) ?_ ?_ ?_ ?_
      · intro A hA
        have hA := mem_filter.1 (mem_coe.1 hA)
        exact mem_coe.2 (mem_filter.2 ⟨hGc A hA.1, by simp, by simp⟩)
      · intro A hA
        have hA := mem_filter.1 (mem_coe.1 hA)
        exact mem_coe.2 (mem_filter.2 ⟨hGa A hA.1, by simp, by simp⟩)
      · intro A hA
        obtain ⟨_, h1, h2⟩ := mem_filter.1 (mem_coe.1 hA)
        refine sdiff_union_of_subset fun a ha => ?_
        rcases mem_insert.1 ha with rfl | h3
        · exact h1
        · rw [mem_singleton] at h3; subst h3; exact h2
      · intro A hA
        obtain ⟨_, h1, h2⟩ := mem_filter.1 (mem_coe.1 hA)
        refine union_sdiff_cancel_right (disjoint_right.2 fun a ha => ?_)
        rcases mem_insert.1 ha with rfl | h3
        · exact h1
        · rw [mem_singleton] at h3; subst h3; exact h2
    have hsum : ∑ A ∈ G, (sgn x A + sgn y A) = 0 := by
      have e : ∀ A : Finset α, sgn x A + sgn y A
          = 2 * (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) - 2 * (if x ∉ A ∧ y ∉ A then 1 else 0) :=
        fun A => by unfold sgn; by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;> norm_num [h1, h2]
      rw [sum_congr rfl fun A _ => e A, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole,
        hcard, sub_self]
    have hto : ∀ i, ∑ A, (if A ∈ G then (1 : ℝ) else 0) * sgn i A = ∑ A ∈ G, sgn i A := fun i => by
      simp only [ite_mul, one_mul, zero_mul]; simp
    simp only [hto]
    rw [sum_add_distrib] at hsum
    by_cases hxy : x = y
    · subst hxy; simp at hsum ⊢; linarith
    · rw [sum_pair hxy]; exact hsum
  have : (score G : ℝ) = 0 := by
    rw [score_sum, ← sum_sdiff (subset_univ W), sum_eq_zero hW, add_zero, h.cover]
    refine (sum_biUnion (t := id) fun X hX Y hY hXY => ?_).trans (sum_eq_zero hO)
    exact h.disj X hX Y hY hXY
  unfold nscore; rw [this, zero_div]

/-- Either every point outside `W` is a member, or at most half of the sets are allowed. -/
lemma Setup.outer_density (h : Setup F W O) :
    (∀ x ∉ W, {x} ∈ F) ∨ density (cyl F (univ \ W) ∅) ≤ 1 / 2 := by
  by_cases hall : ∀ x ∉ W, {x} ∈ F
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨x, hxW, hx⟩ := hall
  obtain ⟨X, hX, hxX⟩ : ∃ X ∈ O, x ∈ X := by
    have : x ∈ univ \ W := by simp [hxW]
    rw [h.cover] at this
    exact mem_biUnion.1 this
  -- the block of `x` never splits
  have key : ∀ t : Finset α, x ∉ t → t ∈ cyl F (univ \ W) ∅ → insert x t ∈ cyl F (univ \ W) ∅ →
      False := fun t hxt h1 h2 => by
    rw [mem_outer] at h1 h2
    have c1 := h.clear_many (O.erase X) (erase_subset X O) _ h1
    have c2 := h.clear_many (O.erase X) (erase_subset X O) _ h2
    have hin : ∀ a, a ∈ X ↔ (a ∉ W ∧ a ∉ (O.erase X).biUnion id) := fun a => by
      constructor
      · intro ha
        have : a ∈ univ \ W := by rw [h.cover]; exact mem_biUnion.2 ⟨X, hX, ha⟩
        refine ⟨(mem_sdiff.1 this).2, fun h3 => ?_⟩
        obtain ⟨Y, hY, haY⟩ := mem_biUnion.1 h3
        obtain ⟨hne, hY⟩ := mem_erase.1 hY
        exact disjoint_left.1 (h.disj X hX Y hY hne.symm) ha haY
      · rintro ⟨h3, h4⟩
        have : a ∈ univ \ W := by simp [h3]
        rw [h.cover] at this
        obtain ⟨Y, hY, haY⟩ := mem_biUnion.1 this
        by_cases hYX : Y = X
        · subst hYX; exact haY
        · exact absurd (mem_biUnion.2 ⟨Y, mem_erase.2 ⟨hYX, hY⟩, haY⟩) h4
    have e1 : (t \ W) \ (O.erase X).biUnion id = t ∩ X := by
      ext a; have := hin a; simp only [mem_sdiff, mem_inter]; tauto
    have e2 : (insert x t \ W) \ (O.erase X).biUnion id = insert x t ∩ X := by
      ext a; have := hin a; simp only [mem_sdiff, mem_inter]; tauto
    rw [e1] at c1; rw [e2] at c2
    obtain ⟨a, b, rfl⟩ := h.shape X hX
    -- the other point of the pair
    obtain ⟨y, hy⟩ : ∃ y, ({a, b} : Finset α) = {x, y} := by
      rcases mem_insert.1 hxX with rfl | h3
      · exact ⟨b, rfl⟩
      · rw [mem_singleton] at h3; subst h3; exact ⟨a, pair_comm a x⟩
    rw [hy] at c1 c2 hX
    by_cases hyt : y ∈ t
    · have hne : x ≠ y := by rintro rfl; exact hxt hyt
      have e3 : t ∩ {x, y} = {y} := by
        ext c; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h3, rfl | rfl⟩; exacts [absurd h3 hxt, rfl]
        · rintro rfl; exact ⟨hyt, Or.inr rfl⟩
      rw [e3] at c1
      have hyy : ({y, y} : Finset α) ∈ F := by simpa using c1
      have := clear_pair h.union h.half hyy (h.mem _ hX)
      have e4 : ({x, y} : Finset α) \ {y, y} = {x} := by
        ext c; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h3 | h3, h4⟩; exacts [h3, absurd (Or.inl h3) h4]
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hne]⟩
      rw [e4] at this; exact hx this
    · have e3 : insert x t ∩ {x, y} = {x} := by
        ext c; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h3, h4⟩
          rcases h4 with h4 | h4
          · exact h4
          · subst h4; rcases h3 with h3 | h3; exacts [h3, absurd h3 hyt]
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [e3] at c2; exact hx c2
  have h1 : (#(cyl F (univ \ W) ∅) : ℝ) ≤ 2 ^ (Fintype.card α - 1) := by
    rw [card_real, sum_univ_split x]
    have h2 : ∀ t ∈ (univ.erase x).powerset, ((if t ∈ cyl F (univ \ W) ∅ then (1 : ℝ) else 0)
        + if insert x t ∈ cyl F (univ \ W) ∅ then (1 : ℝ) else 0) ≤ 1 := fun t ht => by
      have := key t (notMem_low ht)
      by_cases h3 : t ∈ cyl F (univ \ W) ∅ <;> by_cases h4 : insert x t ∈ cyl F (univ \ W) ∅
      · exact (this h3 h4).elim
      all_goals simp [h3, h4]
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, card_powerset, card_erase_of_mem (mem_univ x), card_univ]; simp
  unfold density
  rw [two_pow_card x, div_le_div_iff₀ (by positivity) two_pos]; linarith

end

end Sixteenth
