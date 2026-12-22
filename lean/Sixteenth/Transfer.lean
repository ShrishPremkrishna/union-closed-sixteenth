import Sixteenth.Down

/-! Proposition 7 (weighted transfer) and Lemma 8 (redistribution). -/

open Finset

set_option linter.unusedSectionVars false

namespace Sixteenth

variable {α : Type*} [DecidableEq α] [Fintype α] {B H : Finset (Finset α)}

/-! ## Sums over the cube -/

lemma notMem_low {i : α} {t : Finset α} (ht : t ∈ ((univ : Finset α).erase i).powerset) : i ∉ t :=
  fun h => notMem_erase i univ (mem_powerset.1 ht h)

lemma sum_univ_split (i : α) (f : Finset α → ℝ) :
    ∑ s, f s = ∑ t ∈ (univ.erase i).powerset, (f t + f (insert i t)) := by
  rw [← sum_split (mem_univ i) f, powerset_univ]

lemma sum_mem_powerset (S : Finset α) (F : α → Finset α → ℝ) :
    ∑ y ∈ S.powerset, ∑ j ∈ y, F j y
      = ∑ j ∈ S, ∑ t ∈ (S.erase j).powerset, F j (insert j t) := by
  have h1 : ∀ y ∈ S.powerset, ∑ j ∈ y, F j y = ∑ j ∈ S, if j ∈ y then F j y else 0 :=
    fun y hy => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hy)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_split hj]
  refine sum_congr rfl fun t ht => ?_
  have : j ∉ t := fun h => notMem_erase j S (mem_powerset.1 ht h)
  simp [this]

/-- Exchange the direction of an edge and the point carrying the weight. -/
lemma sum_edges (F : α → α → Finset α → ℝ) :
    ∑ j, ∑ i ∈ univ.erase j, ∑ t ∈ ((univ.erase j).erase i).powerset, F i j (insert j t)
      = ∑ i, ∑ y ∈ (univ.erase i).powerset, ∑ j ∈ y, F i j y := by
  have h1 : ∀ i : α, ∑ y ∈ (univ.erase i).powerset, ∑ j ∈ y, F i j y
      = ∑ j ∈ univ.erase i, ∑ t ∈ ((univ.erase j).erase i).powerset, F i j (insert j t) :=
    fun i => by
      rw [sum_mem_powerset]
      exact sum_congr rfl fun j _ => by rw [erase_right_comm]
  rw [sum_congr rfl fun i _ => h1 i]
  exact sum_comm' fun x y => by simp [ne_comm]

lemma sum_sgn (y : Finset α) : ∑ i, sgn i y = 2 * (#y : ℝ) - Fintype.card α := by
  have : ∀ i, sgn i y = 2 * (if i ∈ y then (1 : ℝ) else 0) - 1 := fun i => by
    unfold sgn; split_ifs <;> norm_num
  simp only [this, sum_sub_distrib, ← mul_sum]
  simp

/-- Total increment of a function on the cube. -/
lemma sum_increments (f : Finset α → ℝ) :
    ∑ i, ∑ t ∈ (univ.erase i).powerset, (f (insert i t) - f t) = ∑ y, f y * ∑ i, sgn i y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul_sgn (mem_univ i), powerset_univ]

/-! ## Tails -/

/-- The coefficient `t_j / (j (j + 1))`. -/
noncomputable def coef (t : ℕ → ℝ) (j : ℕ) : ℝ := t j / (j * (j + 1))

lemma coef_nonneg {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) (j : ℕ) : 0 ≤ coef t j := by
  rcases j with _ | j
  · simp [coef]
  · exact div_nonneg (ht _ (by omega)).1 (by positivity)

lemma coef_summable {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) : Summable (coef t) := by
  refine Summable.of_nonneg_of_le (coef_nonneg ht) (fun j => ?_)
    (Real.summable_one_div_nat_pow.2 (one_lt_two))
  rcases j with _ | j
  · simp [coef]
  · unfold coef
    refine div_le_div₀ zero_le_one (ht _ (by omega)).2 (by positivity) ?_
    push_cast; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma tail_eq (t : ℕ → ℝ) (m : ℕ) : tail t m = ∑' j, if m ≤ j then coef t j else 0 := rfl

lemma tail_summable {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) (m : ℕ) :
    Summable fun j => if m ≤ j then coef t j else 0 := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (coef_summable ht)
  · split_ifs; exacts [coef_nonneg ht j, le_rfl]
  · split_ifs; exacts [le_rfl, coef_nonneg ht j]

lemma tail_nonneg {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) (m : ℕ) : 0 ≤ tail t m :=
  tsum_nonneg fun j => by
    change 0 ≤ if m ≤ j then coef t j else 0
    split_ifs; exacts [coef_nonneg ht j, le_rfl]

lemma tail_anti {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) {l m : ℕ} (h : l ≤ m) :
    tail t m ≤ tail t l := by
  rw [tail_eq, tail_eq]
  refine (tail_summable ht m).tsum_le_tsum (fun j => ?_) (tail_summable ht l)
  by_cases h1 : m ≤ j
  · simp [h1, h.trans h1]
  · simp only [h1, ite_false]; split_ifs; exacts [coef_nonneg ht j, le_rfl]

/-- Write a function of the fibre size as a combination of the level sets. -/
lemma sum_tail {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) (f : Finset α → ℝ) :
    ∑ y ∈ up B, tail t (size B y) * f y = ∑' j, coef t j * ∑ y ∈ level B j, f y := by
  simp only [tail_eq, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun y _ => (tail_summable ht _).mul_right _]
  refine tsum_congr fun j => ?_
  have : level B j = {y ∈ up B | size B y ≤ j} := rfl
  rw [this, mul_sum, sum_filter]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

lemma beta_eq (hB : UnionClosed B) (j : ℕ) :
    beta B j * 2 ^ Fintype.card α = ∑ y ∈ level B j, ∑ i, sgn i y := by
  rw [beta, div_mul_cancel₀ _ (by positivity), boundary_up (fun _ _ => by simp)
    (fun t ht i _ => level_up hB ht (subset_insert i t)), sum_comm]

/-- The right side of (8), as a sum over the upset. -/
lemma sum_beta (hB : UnionClosed B) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ j → 0 ≤ t j ∧ t j ≤ 1) :
    ∑ y ∈ up B, tail t (size B y) * ∑ i, sgn i y
      = 2 ^ Fintype.card α * ∑' j : ℕ, t j * beta B j / (j * (j + 1)) := by
  rw [sum_tail ht, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← beta_eq hB, coef]; ring

lemma sum_by_value {ι : Type*} (T : Finset ι) (M : ι → ℕ) (R : Finset ℕ) (hR : ∀ x ∈ T, M x ∈ R)
    (F : ℕ → ι → ℝ) : ∑ m ∈ R, ∑ x ∈ T with M x = m, F m x = ∑ x ∈ T, F (M x) x := by
  rw [← sum_fiberwise_of_maps_to hR (fun x => F (M x) x)]
  exact sum_congr rfl fun m _ => sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

lemma mul_eta (h : ℕ → ℝ) (m : ℕ) : h m * eta B m
    = (∑ X ∈ B with fibreSize B X = m, h m * (2 * (fibreEdges B X : ℝ) / m))
      / 2 ^ Fintype.card α := by
  rw [eta, ← mul_div_assoc, mul_sum]

lemma sum_eta_aux (h : ℕ → ℝ) (R : Finset ℕ) (hR : ∀ X ∈ B, fibreSize B X ∈ R) (D : ℝ)
    (hD : D = 2 ^ Fintype.card α) :
    ∑ m ∈ R, h m * eta B m
      = (∑ X ∈ B, h (fibreSize B X) * (2 * (fibreEdges B X : ℝ) / fibreSize B X)) / D := by
  have e := sum_by_value B (fibreSize B) R hR (fun m X => h m * (2 * (fibreEdges B X : ℝ) / m))
  rw [← e, sum_div]
  exact sum_congr rfl fun m _ => by rw [mul_eta, hD]

/-- The left side of (8), as a sum over the members. -/
lemma sum_eta (h : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (2 ^ Fintype.card α), h m * eta B m
      = (∑ X ∈ B, h (fibreSize B X) * (2 * fibreEdges B X / fibreSize B X))
        / 2 ^ Fintype.card α :=
  sum_eta_aux h _ (fun X hX => mem_Icc.2 ⟨fibreSize_pos hX, fibreSize_le X⟩) _ rfl

/-- Total size of the residues, weighted by a function of the fibre size. -/
lemma sum_residues (hB : UnionClosed B) (φ : ℕ → ℝ) :
    ∑ y ∈ up B, (#(y \ core B y) : ℝ) * φ (size B y)
      = ∑ X ∈ B, (fibreEdges B X : ℝ) * φ (fibreSize B X) := by
  rw [sum_up hB]
  refine sum_congr rfl fun X hX => ?_
  rw [sum_core hX, fibreEdges]; push_cast; rw [sum_mul]
  refine sum_congr rfl fun Z hZ => ?_
  obtain ⟨hd, hc⟩ := mem_fibre.1 hZ
  rw [size, hc, union_sdiff_cancel_left hd.symm]

/-! ## The edge inequality -/

/-- The first indicator of (10), divided by `m` and multiplied by the price. -/
noncomputable def gain (B : Finset (Finset α)) (g : ℕ → ℝ) (i : α) (X : Finset α) : ℝ :=
  if i ∉ X ∧ insert i X ∈ B then g (fibreSize B X) / fibreSize B X else 0

/-- The second indicator of (10). -/
noncomputable def loss (B : Finset (Finset α)) (g : ℕ → ℝ) (i : α) (Y : Finset α) : ℝ :=
  if i ∈ Y ∧ Y.erase i ∈ B then g (fibreSize B (Y.erase i)) / fibreSize B Y else 0

/-- The number `d = |Y \ (X + i)|` of residual points entering the core. -/
def entering (B : Finset (Finset α)) (i : α) (y : Finset α) : ℕ :=
  #(core B (insert i y) \ insert i (core B y))

/-- Inequality (10). -/
lemma edge_ineq (hB : UnionClosed B) {t g h : ℕ → ℝ} (hp : Prices t g h) {y : Finset α} {i : α}
    (hy : y ∈ up B) (hi : i ∉ y) :
    2 * (entering B i y * (h (size B y) / size B y))
      ≤ tail t (size B (insert i y)) - tail t (size B y)
        + gain B g i (core B y) - loss B g i (core B (insert i y)) := by
  have hy' : insert i y ∈ up B := up_mono hy (subset_insert i y)
  have hiX : i ∉ core B y := fun h => hi (core_subset B y h)
  have hm : 0 < size B y := size_pos hB hy
  have hl : 0 < size B (insert i y) := size_pos hB hy'
  have hlm : size B (insert i y) ≤ size B y := size_anti hB hy (subset_insert i y)
  have hm' : (0 : ℝ) < size B y := by exact_mod_cast hm
  have hl' : (0 : ℝ) < size B (insert i y) := by exact_mod_cast hl
  by_cases hiY : i ∈ core B (insert i y)
  · by_cases hE : (core B (insert i y)).erase i ∈ B
    · -- Case 2
      have hX := core_of_erase_mem hi hE
      have hY : insert i (core B y) = core B (insert i y) := by rw [hX, insert_erase hiY]
      have hd : entering B i y = 0 := by simp [entering, hY]
      have e1 : gain B g i (core B y) = g (size B y) / size B y := by
        rw [gain, ite_eq_left ⟨hiX, by rw [hY]; exact core_mem hB hy'⟩]; rfl
      have e2 : loss B g i (core B (insert i y)) = g (size B y) / size B (insert i y) := by
        rw [loss, ite_eq_left ⟨hiY, hE⟩, ← hX]; rfl
      rw [hd, e1, e2]
      rcases hlm.lt_or_eq with hlt | heq
      · have := hp.adjacent _ _ hl hlt
        have e3 : g (size B y) * (1 / (size B (insert i y) : ℝ) - 1 / size B y)
            = g (size B y) / size B (insert i y) - g (size B y) / size B y := by ring
        rw [e3] at this
        push_cast; linarith
      · rw [heq]; simp
    · -- Case 3
      have e2 : loss B g i (core B (insert i y)) = 0 := ite_eq_right fun h => hE h.2
      have hXY : core B y ⊆ core B (insert i y) := core_mono (subset_insert i y)
      have hd : 1 ≤ entering B i y := by
        refine card_pos.2 (sdiff_nonempty.2 fun hs => hE ?_)
        have : core B (insert i y) = insert i (core B y) :=
          subset_antisymm hs (insert_subset hiY hXY)
        rw [this, erase_insert hiX]; exact core_mem hB hy
      have hres := residues hB hy hi hiY
      have hr := hp.residual (entering B i y) (size B (insert i y)) (size B y)
        (if insert i (core B y) ∈ B then 1 else 0) hd hl (by split_ifs <;> simp) hres
      have e1 : gain B g i (core B y)
          = ((if insert i (core B y) ∈ B then 1 else 0 : ℕ) : ℝ) * g (size B y) / size B y := by
        unfold gain
        by_cases h : insert i (core B y) ∈ B
        · simp only [hiX, h, not_false_eq_true, and_self, ite_true, Nat.cast_one, one_mul]; rfl
        · simp [h]
      rw [e1, e2, sub_zero]
      have e3 : 2 * (entering B i y * (h (size B y) / size B y))
          = (2 * entering B i y * h (size B y)) / size B y := by ring
      rw [e3, div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
      linarith
  · -- Case 1
    have hX := core_insert_of_notMem hiY hB hy
    have hs : size B (insert i y) = size B y := by unfold size; rw [hX]
    have hd : entering B i y = 0 := by
      unfold entering; rw [hX, card_eq_zero, sdiff_eq_empty_iff_subset]; exact subset_insert _ _
    have e1 : gain B g i (core B y) = 0 := ite_eq_right fun h => hiY
      (le_core h.2 (insert_subset_insert i (core_subset B y)) (mem_insert_self i _))
    have e2 : loss B g i (core B (insert i y)) = 0 := ite_eq_right fun h => hiY h.1
    rw [hd, e1, e2, hs]; simp

/-! ## Cancellation of the indicators -/

lemma sum_gain (hB : UnionClosed B) (g : ℕ → ℝ) (i : α) :
    ∑ y ∈ (univ.erase i).powerset, (if y ∈ up B then gain B g i (core B y) else 0)
      = ∑ X ∈ B, if i ∉ X ∧ insert i X ∈ B then g (fibreSize B X) else 0 := by
  have h1 : ∑ y ∈ up B, gain B g i (core B y)
      = ∑ X ∈ B, if i ∉ X ∧ insert i X ∈ B then g (fibreSize B X) else 0 := by
    rw [sum_up_core hB]
    refine sum_congr rfl fun X hX => ?_
    have : (fibreSize B X : ℝ) ≠ 0 := by exact_mod_cast (fibreSize_pos hX).ne'
    unfold gain; split_ifs
    · field_simp
    · simp
  rw [← h1]
  have h2 : ∑ y ∈ up B, gain B g i (core B y)
      = ∑ y, if y ∈ up B then gain B g i (core B y) else 0 := by simp
  rw [h2, sum_univ_split i]
  refine sum_congr rfl fun t _ => ?_
  have : gain B g i (core B (insert i t)) = 0 := ite_eq_right fun h => h.1
    (le_core h.2 (insert_subset (mem_insert_self i t) (core_subset B _)) (mem_insert_self i _))
  simp [this]

lemma sum_loss (hB : UnionClosed B) (g : ℕ → ℝ) (i : α) :
    ∑ y ∈ (univ.erase i).powerset,
        (if insert i y ∈ up B then loss B g i (core B (insert i y)) else 0)
      = ∑ X ∈ B, if i ∉ X ∧ insert i X ∈ B then g (fibreSize B X) else 0 := by
  have h1 : ∑ y ∈ up B, loss B g i (core B y)
      = ∑ Y ∈ B, if i ∈ Y ∧ Y.erase i ∈ B then g (fibreSize B (Y.erase i)) else 0 := by
    rw [sum_up_core hB]
    refine sum_congr rfl fun X hX => ?_
    have : (fibreSize B X : ℝ) ≠ 0 := by exact_mod_cast (fibreSize_pos hX).ne'
    unfold loss; split_ifs
    · field_simp
    · simp
  have h2 : ∑ y ∈ up B, loss B g i (core B y)
      = ∑ y, if y ∈ up B then loss B g i (core B y) else 0 := by simp
  have h3 : ∑ y ∈ (univ.erase i).powerset,
        (if insert i y ∈ up B then loss B g i (core B (insert i y)) else 0)
      = ∑ y ∈ up B, loss B g i (core B y) := by
    rw [h2, sum_univ_split i]
    refine sum_congr rfl fun t ht => ?_
    have : loss B g i (core B t) = 0 := ite_eq_right fun h => notMem_low ht (core_subset B t h.1)
    simp [this]
  rw [h3, h1, ← sum_filter, ← sum_filter]
  refine sum_nbij' (fun Y => Y.erase i) (fun X => insert i X) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    obtain ⟨hY, hi, hE⟩ := mem_filter.1 hY
    exact mem_filter.2 ⟨hE, notMem_erase i Y, by rwa [insert_erase hi]⟩
  · intro X hX
    obtain ⟨hX, hi, hI⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨hI, mem_insert_self i X, by rwa [erase_insert hi]⟩
  · intro Y hY; exact insert_erase (mem_filter.1 hY).2.1
  · intro X hX; exact erase_insert (mem_filter.1 hX).2.1
  · intro Y _; rfl

/-! ## The transfer -/

/-- The weight `w_j` of the set `t` omitting `j`. -/
noncomputable def weight (B : Finset (Finset α)) (h : ℕ → ℝ) (j : α) (t : Finset α) : ℝ :=
  if insert j t ∈ up B ∧ j ∉ core B (insert j t) then
    h (size B (insert j t)) / size B (insert j t) else 0

/-- Falls along one edge, summed over `j`. -/
lemma falls (hB : UnionClosed B) {t g h : ℕ → ℝ} (hp : Prices t g h) {y : Finset α} {i : α}
    (hi : i ∉ y) :
    ∑ j ∈ y, max (weight B h j (y.erase j) - weight B h j (insert i (y.erase j))) 0
      ≤ if y ∈ up B then entering B i y * (h (size B y) / size B y) else 0 := by
  have hw : ∀ j s, 0 ≤ weight B h j s := fun j s => by
    unfold weight; split_ifs with hs
    · exact div_nonneg (hp.h_mem _ (size_pos hB hs.1)).1 (Nat.cast_nonneg _)
    · exact le_rfl
  have e1 : ∀ j ∈ y, weight B h j (y.erase j)
      = if y ∈ up B ∧ j ∉ core B y then h (size B y) / size B y else 0 := fun j hj => by
    rw [weight, insert_erase hj]
  have e2 : ∀ j ∈ y, weight B h j (insert i (y.erase j))
      = if insert i y ∈ up B ∧ j ∉ core B (insert i y) then
          h (size B (insert i y)) / size B (insert i y) else 0 := fun j hj => by
    rw [weight, Finset.insert_comm, insert_erase hj]
  split_ifs with hy
  · have hy' : insert i y ∈ up B := up_mono hy (subset_insert i y)
    have hc : 0 ≤ h (size B y) / size B y :=
      div_nonneg (hp.h_mem _ (size_pos hB hy)).1 (Nat.cast_nonneg _)
    have hr := hp.h_ratio _ _ (size_pos hB hy') (size_anti hB hy (subset_insert i y))
    calc _ ≤ ∑ j ∈ y, if j ∈ core B (insert i y) \ insert i (core B y) then
            h (size B y) / size B y else 0 := by
          refine sum_le_sum fun j hj => ?_
          have hji : j ≠ i := by rintro rfl; exact hi hj
          rw [e1 j hj, e2 j hj]
          simp only [hy, hy', true_and, mem_sdiff, mem_insert, hji, false_or]
          by_cases h1 : j ∈ core B y
          · simp only [h1, not_true_eq_false, ite_false, and_false]
            have h6 : 0 ≤ h (size B (insert i y)) / size B (insert i y) :=
              div_nonneg (hp.h_mem _ (size_pos hB hy')).1 (Nat.cast_nonneg _)
            split_ifs <;> simp [h6]
          · by_cases h2 : j ∈ core B (insert i y)
            · simp only [h1, h2, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
                and_self, sub_zero]
              exact max_le le_rfl hc
            · simp only [h1, h2, not_false_eq_true, ite_true, false_and, ite_false]
              exact max_le (sub_nonpos.2 hr) le_rfl
      _ ≤ entering B i y * (h (size B y) / size B y) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun a ha => ?_)) hc
          exact (mem_filter.1 ha).2
  · refine (sum_eq_zero fun j hj => ?_).le
    rw [e1 j hj]
    simp only [hy, false_and, ite_false, zero_sub]
    exact max_eq_right (neg_nonpos.2 (hw _ _))

/-- The transfer, keeping any slack `δ` in the edge inequality (10). -/
theorem transfer_slack (hB : UnionClosed B) (hBH : Absorbs B H) {lam : ℝ}
    (hl : LinkConstant H lam) {t g h : ℕ → ℝ} (hp : Prices t g h) (δ : α → Finset α → ℝ)
    (hδ : ∀ i y, y ∈ up B → i ∉ y → 2 * (entering B i y * (h (size B y) / size B y)) + δ i y
      ≤ tail t (size B (insert i y)) - tail t (size B y)
        + gain B g i (core B y) - loss B g i (core B (insert i y)))
    (hδ0 : ∀ i y, y ∉ up B → δ i y ≤ 0) :
    lam * ∑ X ∈ B, h (fibreSize B X) * (2 * fibreEdges B X / fibreSize B X)
        + ∑ i, ∑ y ∈ (univ.erase i).powerset, δ i y
      ≤ ∑ y ∈ up B, tail t (size B y) * ∑ i, sgn i y := by
  have hw : ∀ j s, 0 ≤ weight B h j s := fun j s => by
    unfold weight; split_ifs with hs
    · exact div_nonneg (hp.h_mem _ (size_pos hB hs.1)).1 (Nat.cast_nonneg _)
    · exact le_rfl
  -- smoothing, for each `j`
  have h1 : ∀ j, lam * ∑ s ∈ (univ.erase j).powerset, weight B h j s
      ≤ ∑ i ∈ univ.erase j, ∑ s ∈ ((univ.erase j).erase i).powerset,
        max (weight B h j s - weight B h j (insert i s)) 0 := fun j => by
    refine smooth_down (univ.erase j) (fun s => s ∈ link H j) ?_ lam
      (fun W hW hd hdis => hl j W hW hd (disjoint_left.2 hdis)) _ (hw j) ?_
    · intro s u hsu hu hs
      obtain ⟨_, _, Y, hY, hjY, hYs⟩ := (mem_filter.1 hs)
      refine mem_filter.2 ⟨mem_univ _, fun h => notMem_erase j univ (hu h), Y, hY, hjY,
        hYs.trans (insert_subset_insert j hsu)⟩
    · intro s _ hs
      obtain ⟨_, _, Y, hY, hjY, hYs⟩ := (mem_filter.1 hs)
      refine ite_eq_right fun ⟨h2, h3⟩ => h3 ?_
      exact le_core (hBH _ (core_mem hB h2) _ hY) (union_subset (core_subset B _) hYs)
        (mem_union_right _ hjY)
  -- total mass
  have h2 : ∑ j, ∑ s ∈ (univ.erase j).powerset, weight B h j s
      = ∑ X ∈ B, (fibreEdges B X : ℝ) * (h (fibreSize B X) / fibreSize B X) := by
    have e := sum_mem_powerset (univ : Finset α) (fun j y =>
      if y ∈ up B ∧ j ∉ core B y then h (size B y) / size B y else 0)
    rw [← sum_residues hB (fun m => h m / m)]
    refine e.symm.trans ?_
    rw [powerset_univ]
    have : ∀ y : Finset α, (∑ j ∈ y, if y ∈ up B ∧ j ∉ core B y then h (size B y) / size B y else 0)
        = if y ∈ up B then (#(y \ core B y) : ℝ) * (h (size B y) / size B y) else 0 := fun y => by
      by_cases hy : y ∈ up B
      · simp only [hy, true_and, ite_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul, sdiff_eq_filter]
      · simp [hy]
    simp only [this]; simp
  -- falls
  have h3 : ∑ j, ∑ i ∈ univ.erase j, ∑ s ∈ ((univ.erase j).erase i).powerset,
        max (weight B h j s - weight B h j (insert i s)) 0
      = ∑ i, ∑ y ∈ (univ.erase i).powerset, ∑ j ∈ y,
        max (weight B h j (y.erase j) - weight B h j (insert i (y.erase j))) 0 := by
    rw [← sum_edges fun i j y =>
      max (weight B h j (y.erase j) - weight B h j (insert i (y.erase j))) 0]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun s hs => ?_
    have : j ∉ s := fun h => notMem_erase j univ (mem_of_mem_erase (mem_powerset.1 hs h))
    rw [erase_insert this]
  -- the edge inequality, on every edge
  let π : Finset α → ℝ := fun y => if y ∈ up B then tail t (size B y) else 0
  have h4 : ∀ i, ∀ y ∈ (univ.erase i).powerset,
      2 * ∑ j ∈ y, max (weight B h j (y.erase j) - weight B h j (insert i (y.erase j))) 0 + δ i y
        ≤ (π (insert i y) - π y) + (if y ∈ up B then gain B g i (core B y) else 0)
          - (if insert i y ∈ up B then loss B g i (core B (insert i y)) else 0) := fun i y hy => by
    have hi := notMem_low hy
    have hf := falls hB hp hi
    by_cases hyU : y ∈ up B
    · have hyU' : insert i y ∈ up B := up_mono hyU (subset_insert i y)
      have := hδ i y hyU hi
      simp only [π, hyU, hyU', ite_true] at hf ⊢
      linarith
    · have hπ : 0 ≤ π (insert i y) := by
        simp only [π]; split_ifs; exacts [tail_nonneg hp.t_mem _, le_rfl]
      have hloss : (if insert i y ∈ up B then loss B g i (core B (insert i y)) else 0) = 0 := by
        split_ifs with h5
        · refine ite_eq_right fun h6 => hyU (mem_up.2 ⟨_, h6.2, fun a ha => ?_⟩)
          obtain ⟨h7, h8⟩ := mem_erase.1 ha
          exact (mem_insert.1 (core_subset B _ h8)).resolve_left h7
        · rfl
      rw [hloss]
      simp only [hyU, ite_false] at hf ⊢
      have : π y = 0 := ite_eq_right hyU
      have := hδ0 i y hyU
      linarith
  have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset α)) => sum_le_sum (h4 i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h5
  simp only [sum_gain hB, sum_loss hB, add_sub_cancel_right] at h5
  have h6 := sum_increments π
  simp only [sum_sub_distrib] at h6
  have h7 : ∑ y, π y * ∑ i, sgn i y = ∑ y ∈ up B, tail t (size B y) * ∑ i, sgn i y := by
    simp [π, ite_mul]
  have h8 := sum_le_sum fun j (_ : j ∈ (univ : Finset α)) => h1 j
  rw [← mul_sum, h2, h3] at h8
  have h9 : ∑ X ∈ B, h (fibreSize B X) * (2 * fibreEdges B X / fibreSize B X)
      = 2 * ∑ X ∈ B, (fibreEdges B X : ℝ) * (h (fibreSize B X) / fibreSize B X) := by
    rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
  rw [h9, ← h7, ← h6]
  linarith

theorem transfer_core (hB : UnionClosed B) (hBH : Absorbs B H) {lam : ℝ}
    (hl : LinkConstant H lam) {t g h : ℕ → ℝ} (hp : Prices t g h) :
    lam * ∑ X ∈ B, h (fibreSize B X) * (2 * fibreEdges B X / fibreSize B X)
      ≤ ∑ y ∈ up B, tail t (size B y) * ∑ i, sgn i y := by
  have := transfer_slack hB hBH hl hp (fun _ _ => 0)
    (fun i y hy hi => by rw [add_zero]; exact edge_ineq hB hp hy hi) (fun _ _ _ => le_rfl)
  simpa using this

/-- **Proposition 7.** -/
theorem transfer : TransferStatement α := fun B H lam t g h hB hBH _ hl hp => by
  have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have := transfer_core hB hBH hl hp
  rw [sum_beta hB hp.t_mem] at this
  rw [sum_eta, ← mul_div_assoc, div_le_iff₀ hN]
  linarith

/-! ## Redistribution -/

lemma one_mem : ∀ j, 1 ≤ j → (0 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) j ∧ (fun _ : ℕ => (1 : ℝ)) j ≤ 1 :=
  fun _ _ => ⟨zero_le_one, le_rfl⟩

lemma tail_one {m : ℕ} (hm : 1 ≤ m) : tail (fun _ => 1) m = 1 / m := by
  have hs : ∀ k, m ≤ k → ∑ j ∈ range k, (if m ≤ j then coef (fun _ => 1) j else 0)
      = 1 / (m : ℝ) - 1 / k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact sum_eq_zero fun j hj => ite_eq_right (not_le.2 (mem_range.1 hj))
    | succ k hk ih =>
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hm.trans hk
      rw [sum_range_succ, ih, ite_eq_left hk, coef]; push_cast; field_simp; ring
  have h1 := (tail_summable one_mem m).hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun k : ℕ => 1 / (m : ℝ) - 1 / k) Filter.atTop (nhds (1 / m - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop m] with k hk using (hs k hk).symm

lemma score_eq (G : Finset (Finset α)) : (score G : ℝ) = ∑ X ∈ G, ∑ i, sgn i X := by
  unfold score; push_cast
  exact sum_congr rfl fun X _ => (sum_sgn X).symm

/-- A set together with its residue. -/
lemma sum_spread (hB : UnionClosed B) :
    ∑ y ∈ up B, 1 / (size B y : ℝ) * ∑ i, sgn i y
      = score B + ∑ X ∈ B, 2 * (fibreEdges B X : ℝ) / fibreSize B X := by
  rw [sum_up hB, score_eq, ← sum_add_distrib]
  refine sum_congr rfl fun X hX => ?_
  have hM : (fibreSize B X : ℝ) ≠ 0 := by exact_mod_cast (fibreSize_pos hX).ne'
  rw [sum_core hX]
  have : ∀ Z ∈ fibre B X, 1 / (size B (X ∪ Z) : ℝ) * ∑ i, sgn i (X ∪ Z)
      = 1 / fibreSize B X * ∑ i, sgn i X + 2 / fibreSize B X * #Z := fun Z hZ => by
    obtain ⟨hd, hc⟩ := mem_fibre.1 hZ
    rw [size, hc, sum_sgn, sum_sgn, card_union_of_disjoint hd.symm]; push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul]
  have e : (#(fibre B X) : ℝ) = fibreSize B X := rfl
  have e' : ∑ Z ∈ fibre B X, (#Z : ℝ) = fibreEdges B X := by unfold fibreEdges; push_cast; rfl
  rw [e, e']; field_simp

lemma redistribution_identity (hB : UnionClosed B) :
    (score B : ℝ) / 2 ^ Fintype.card α
      = ∑' j : ℕ, beta B j / (j * (j + 1)) - ∑ m ∈ Icc 1 (2 ^ Fintype.card α), eta B m := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have h1 := sum_beta hB one_mem
  have h2 : ∑ y ∈ up B, tail (fun _ => 1) (size B y) * ∑ i, sgn i y
      = ∑ y ∈ up B, 1 / (size B y : ℝ) * ∑ i, sgn i y :=
    sum_congr rfl fun y hy => by rw [tail_one (size_pos hB hy)]
  rw [h2, sum_spread hB] at h1
  have h3 := sum_eta (B := B) (fun _ => 1)
  simp only [one_mul] at h1 h3
  rw [h3, eq_sub_iff_add_eq, ← add_div, h1]
  field_simp

end Sixteenth
