import Mathlib
open Order

-- ==========================================
-- Lecture 8: Orders and Lattices
-- ==========================================

/- `Nat` is a linearly ordered semiring. -/
#check ((2 : ℕ) ≤ 3)
#check ((5 : ℕ) < 3)
#check (min 2 5)
#check (max 2 5)

/-- `≤` is reflexive, transitive, and antisymmetric. -/
theorem le_trans_example {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  linarith

theorem le_antisymm_example {a b : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  linarith

-- Type classes: `Preorder`, `PartialOrder`, `LinearOrder`, `BoundedOrder`.
#check (Nat.le_trans)

/-- Bounds: `min a b ≤ a` and `a ≤ max a b`. -/
example (a b : ℕ) : a ≤ max a b := by apply le_max_left
example (a b : ℕ) : min a b ≤ a := by apply min_le_left

#eval (min 3 7 : ℕ)
#eval (max 3 7 : ℕ)
