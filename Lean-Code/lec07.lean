import Mathlib
import Mathlib.Data.Finset.Basic

open Set
open Function

-- ==========================================
-- Lecture 7: Sets, Functions, and Relations
-- ==========================================

-- A set is a predicate; membership is written `a ∈ s`.
def evens : Set ℕ := {n : ℕ | n % 2 = 0}

example : (4 : ℕ) ∈ evens := by norm_num [evens]
example : (5 : ℕ) ∉ evens := by norm_num [evens]

-- Two sets are equal iff they have the same elements (extensionality).
theorem setEq (s t : Set ℕ) : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t :=
  Set.ext_iff

-- Union and intersection.
example : evens ∪ {1} = {n : ℕ | n % 2 = 0 ∨ n = 1} := by
  ext x
  simp [evens]
  tauto

-- Functions: injective, surjective, bijective.
def double : ℕ → ℕ := fun n => 2 * n

example : Function.Injective double := by
  intro a b h
  have : 2 * a = 2 * b := by simpa [double] using h
  have : a = b := by linarith
  exact this

example : ¬ Function.Surjective double := by
  intro h
  have := h 1
  rcases this with ⟨n, hn⟩
  have : 2 * n = 1 := by exact hn
  omega

-- `Finset` is a finite set with computable operations.
#eval (Finset.range 5)
#eval (Finset.filter (fun n => n % 2 = 0) (Finset.range 5))
#eval (Finset.sum (Finset.range 5) (fun n => n))
