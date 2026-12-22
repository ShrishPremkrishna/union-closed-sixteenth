import Mathlib

/-!
# Theorem 1 and Corollaries 2 and 3

Statements for "Union-closed families of density at least one sixteenth". This file has
definitions only and depends on nothing but Mathlib. It was committed before the proof.

The ground set `E` is a finite type `α`, and a family of subsets of `E` is a
`Finset (Finset α)`. The number of members of `F` is `#F`. The number of points is
`Fintype.card α`, so `F` has density `#F / 2 ^ Fintype.card α`.
-/

open Finset

namespace UnionClosedSixteenth

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `F` is closed under unions of two members. -/
def UnionClosed (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- The members of `F` that contain the point `x`. -/
def containing (F : Finset (Finset α)) (x : α) : Finset (Finset α) := {A ∈ F | x ∈ A}

/-- Every point lies in at most half of the members of `F`. -/
def AtMostHalf (F : Finset (Finset α)) : Prop := ∀ x, 2 * #(containing F x) ≤ #F

/-- The number `n` of distinct nonempty subfamilies among the `containing F x`. -/
def distinctPoints (F : Finset (Finset α)) : ℕ := #{C ∈ univ.image (containing F) | C.Nonempty}

/-- `P` is a collection of disjoint nonempty blocks. -/
def IsBlocks (P : Finset (Finset α)) : Prop :=
  (∀ X ∈ P, X.Nonempty) ∧ ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y

/-- All unions of members of `P`, including the empty union. -/
def unionsOf (P : Finset (Finset α)) : Finset (Finset α) := P.powerset.image fun Q => Q.biUnion id

/-- **Theorem 1.** -/
def Theorem1 (α : Type*) [DecidableEq α] [Fintype α] : Prop :=
  ∀ F : Finset (Finset α), F.Nonempty → UnionClosed F → AtMostHalf F →
    (2 : ℝ) ^ distinctPoints F / 16 ≤ #F →
    ∃ P, IsBlocks P ∧ F = unionsOf P

/-- **Corollary 2** (the equality cases). The defect of a block family is the number of points
minus the number of blocks. Density at least `1/16` means defect at most four, and density exactly
`1/16` means defect four. -/
def Corollary2 (α : Type*) [DecidableEq α] [Fintype α] : Prop :=
  ∀ F : Finset (Finset α),
    ((F.Nonempty ∧ UnionClosed F ∧ AtMostHalf F ∧ (1 : ℝ) / 16 ≤ #F / 2 ^ Fintype.card α) ↔
      ∃ P, IsBlocks P ∧ F = unionsOf P ∧ Fintype.card α ≤ #P + 4) ∧
    ((F.Nonempty ∧ UnionClosed F ∧ AtMostHalf F ∧ (#F : ℝ) / 2 ^ Fintype.card α = 1 / 16) ↔
      ∃ P, IsBlocks P ∧ F = unionsOf P ∧ Fintype.card α = #P + 4)

/-- **Corollary 3.** Frankl's conjecture at density at least `1/16`, and a strict majority if the
points are distinguished by the members and `F` is not the whole cube. -/
def Corollary3 (α : Type*) [DecidableEq α] [Fintype α] : Prop :=
  ∀ F : Finset (Finset α), UnionClosed F → (1 : ℝ) / 16 ≤ #F / 2 ^ Fintype.card α →
    ((∃ A ∈ F, A.Nonempty) → ∃ x, #F ≤ 2 * #(containing F x)) ∧
    ((∀ x, (containing F x).Nonempty) → Function.Injective (containing F) → F ≠ univ →
      ∃ x, #F < 2 * #(containing F x))

end UnionClosedSixteenth
