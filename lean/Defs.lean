import Mathlib

/-!
# Cutting a cube into smaller cubes with integer sides: definitions

The small cubes may be rotated and placed at any real position.
-/

namespace CubeCut

open Set

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid box `[0,a] × [0,b] × [0,c]`. -/
def box (a b c : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 ≤ a) ∧ (0 ≤ x 1 ∧ x 1 ≤ b) ∧ (0 ≤ x 2 ∧ x 2 ≤ c)}

/-- A cube of side `s`: any congruent copy of `[0,s]³`, possibly rotated. -/
def IsCube (s : ℝ) (K : Set E3) : Prop := ∃ f : E3 ≃ᵢ E3, K = f '' box s s s

/-- The cube of side `n` can be cut into `k` smaller cubes with integer sides whose greatest common divisor is 1:
their union is the big cube and their interiors are pairwise disjoint. `K i` is cube number `i` and `s i` is its side. -/
def IsCut (n k : ℕ) : Prop :=
  ∃ (s : Fin k → ℕ) (K : Fin k → Set E3),
    (∀ i, 0 < s i ∧ s i < n) ∧ (∀ i, IsCube (s i) (K i)) ∧ (⋃ i, K i) = box n n n ∧
    (∀ i j, i ≠ j → Disjoint (interior (K i)) (interior (K j))) ∧ Finset.univ.gcd s = 1

end CubeCut
