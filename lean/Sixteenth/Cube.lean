import Mathlib

/-! Elementary facts on the cube of subsets of a finite set `S`. -/

open Finset

namespace Sixteenth

variable {α : Type*} [DecidableEq α]

/-- `+1` for membership and `-1` otherwise. -/
def sgn (i : α) (s : Finset α) : ℝ := if i ∈ s then 1 else -1

lemma sgn_sq (i : α) (s : Finset α) : sgn i s ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma abs_sgn (i : α) (s : Finset α) : |sgn i s| = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_insert_self (i : α) (s : Finset α) : sgn i (insert i s) = 1 := by simp [sgn]

lemma sgn_insert_ne {i a : α} (h : i ≠ a) (s : Finset α) : sgn i (insert a s) = sgn i s := by
  simp [sgn, h]

lemma sgn_notMem {i : α} {s : Finset α} (h : i ∉ s) : sgn i s = -1 := by simp [sgn, h]

lemma sum_split {S : Finset α} {i : α} (hi : i ∈ S) (f : Finset α → ℝ) :
    ∑ s ∈ S.powerset, f s = ∑ t ∈ (S.erase i).powerset, (f t + f (insert i t)) := by
  conv_lhs => rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i S), sum_add_distrib]

/-- Pair up endpoints in direction `i`. -/
lemma sum_mul_sgn {S : Finset α} {i : α} (hi : i ∈ S) (f : Finset α → ℝ) :
    ∑ s ∈ S.powerset, f s * sgn i s = ∑ t ∈ (S.erase i).powerset, (f (insert i t) - f t) := by
  rw [sum_split hi]
  refine sum_congr rfl fun t ht => ?_
  have : i ∉ t := fun h => notMem_erase i S (mem_powerset.1 ht h)
  rw [sgn_notMem this, sgn_insert_self]; ring

/-- Sum over the edges of the cube, given by a direction and a lower endpoint. -/
def edge (S : Finset α) (Φ : α → Finset α → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ t ∈ (S.erase i).powerset, Φ i t

lemma edge_insert {S : Finset α} {a : α} (ha : a ∉ S) (Φ : α → Finset α → ℝ) :
    edge (insert a S) Φ =
      ∑ t ∈ S.powerset, Φ a t + edge S (fun i t => Φ i t + Φ i (insert a t)) := by
  unfold edge
  rw [sum_insert ha, erase_insert ha]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hne : a ≠ i := fun h => ha (h ▸ hi)
  rw [erase_insert_of_ne hne, sum_powerset_insert (fun h => ha (mem_of_mem_erase h)),
    sum_add_distrib]

lemma edge_congr {S : Finset α} {Φ Ψ : α → Finset α → ℝ} (h : ∀ i t, Φ i t = Ψ i t) :
    edge S Φ = edge S Ψ := by
  unfold edge; exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => h i t

lemma edge_add (S : Finset α) (Φ Ψ : α → Finset α → ℝ) :
    edge S (fun i t => Φ i t + Ψ i t) = edge S Φ + edge S Ψ := by
  simp [edge, sum_add_distrib]

lemma edge_smul (S : Finset α) (c : ℝ) (Φ : α → Finset α → ℝ) :
    edge S (fun i t => c * Φ i t) = c * edge S Φ := by
  simp [edge, mul_sum]

lemma edge_nonneg {S : Finset α} {Φ : α → Finset α → ℝ} (h : ∀ i t, 0 ≤ Φ i t) :
    0 ≤ edge S Φ := sum_nonneg fun i _ => sum_nonneg fun t _ => h i t

end Sixteenth
