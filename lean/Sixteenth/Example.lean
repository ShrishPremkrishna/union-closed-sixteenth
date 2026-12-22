import Sixteenth.Main
import Sixteenth.Final

/-! The hypotheses can be met and the definitions compute as intended: the family `{L}` on two
points, with itself as witnesses. Here `v = b = 1/4` and `s = 1/2`. -/

open Finset

namespace Sixteenth

/-- The family whose only member is the whole two-point ground set. -/
def top2 : Finset (Finset (Fin 2)) := {univ}

example : up top2 = {univ} := by decide
example : score top2 = 2 := by decide
example : link top2 0 = {{1}} := by decide
example : core top2 univ = univ ∧ fibre top2 univ = {∅} := by decide
example : boundary univ top2 = 2 := by decide

example : 1231 / 519 * density top2 - (score top2 : ℝ) / 2 ^ Fintype.card (Fin 2)
    ≤ 49 / 2076 + 133 / 346 * density (up top2) := by
  have h1 : #(up top2) = 1 := by decide
  have h2 : ∀ j, #(link top2 j) = 1 := by decide
  exact (layer_estimates top2 top2 (by unfold UnionClosed; decide) (by unfold Absorbs; decide)
    (by rw [density, h1]; norm_num) (fun j => by rw [density, h1, h2]; norm_num)).2.2.2.2

end Sixteenth

/-! The definitions of `MainStatement.lean` on small families. -/

namespace UnionClosedSixteenth

/-- One block `{0, 1}` and the unused point `2`: density `1/4`, defect two. -/
example : unionsOf ({{0, 1}} : Finset (Finset (Fin 3))) = {∅, {0, 1}} := by decide
example : distinctPoints ({∅, {0, 1}} : Finset (Finset (Fin 3))) = 1 := by decide
example : AtMostHalf ({∅, {0, 1}} : Finset (Finset (Fin 3))) := by unfold AtMostHalf; decide
example : IsBlocks ({{0, 1}} : Finset (Finset (Fin 3))) := by unfold IsBlocks; decide

/-- Without blocks only the empty union is left. -/
example : unionsOf (∅ : Finset (Finset (Fin 2))) = {∅} := by decide

/-- A union-closed family with a point in more than half of the members. -/
example : ¬AtMostHalf ({∅, {0}, {0, 1}} : Finset (Finset (Fin 2))) := by unfold AtMostHalf; decide

/-- An equality case of Corollary 2: five points and one block. -/
example : let F := unionsOf ({univ} : Finset (Finset (Fin 5)))
    F.Nonempty ∧ UnionClosed F ∧ AtMostHalf F ∧ (#F : ℝ) / 2 ^ Fintype.card (Fin 5) = 1 / 16 :=
  (corollary2 _).2.2 ⟨{univ}, by unfold IsBlocks; decide, rfl, by simp⟩

end UnionClosedSixteenth
