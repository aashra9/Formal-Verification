import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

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

-- ==========================================
-- Worked example 1: min/max are characterized by inequalities
-- ==========================================

-- `min a b = a` holds exactly when `a ≤ b`. For the forward direction,
-- rewrite `a` as `min a b` and use `min_le_right`; the backward direction
-- uses `min_eq_left`.
example (a b : ℕ) : min a b = a ↔ a ≤ b := by
  constructor
  · intro h
    calc
      a = min a b := h.symm
      _ ≤ b := min_le_right a b
  · intro h
    exact min_eq_left h

-- The dual statement for `max`, using `le_max_left` and `max_eq_right`.
example (a b : ℕ) : max a b = b ↔ a ≤ b := by
  constructor
  · intro h
    calc
      a ≤ max a b := le_max_left a b
      _ = b := h
  · intro h
    exact max_eq_right h

-- ==========================================
-- Worked example 2: absorption and lattice operations
-- ==========================================

-- Absorption: `a ≤ max a b`, so `a` is the smaller of `a` and `max a b`.
example (a b : ℕ) : min a (max a b) = a := by
  exact min_eq_left (le_max_left a b)

-- On ℕ the lattice operations `⊔` and `⊓` are definitionally `max` and `min`.
example (a b : ℕ) : a ⊔ b = max a b := rfl
example (a b : ℕ) : a ⊓ b = min a b := rfl

-- On sets they are union and intersection: the lattice order is `⊆`.
example (s t : Set ℕ) : s ⊓ t = s ∩ t := rfl
example (s t : Set ℕ) : s ⊔ t = s ∪ t := rfl

-- Distributivity of min over max (and its dual) is pure order arithmetic;
-- `omega` decides both inequalities at once on natural numbers.
example (a b c : ℕ) : min a (max b c) = max (min a b) (min a c) := by omega
example (a b c : ℕ) : max a (min b c) = min (max a b) (max a c) := by omega

-- ==========================================
-- Worked example 3: upper and lower bounds
-- ==========================================

-- `lowerBounds s` is the set of elements below every element of `s`.
-- Membership unrolls to a function, so `intro n hn` is enough here.
example : 5 ∈ lowerBounds (Set.Ici (5 : ℕ)) := by
  intro n hn
  exact hn

-- `IsLeast s a` packages `a ∈ s` with `a ∈ lowerBounds s`;
-- `IsGreatest` is the dual. `constructor` splits both goals.
example : IsLeast (Set.Ici (5 : ℕ)) 5 := by
  constructor
  · simp
  · intro n hn
    exact hn

example : IsGreatest (Set.Iic (5 : ℕ)) 5 := by
  constructor
  · simp
  · intro n hn
    exact hn

-- ==========================================
-- Worked example 4: antisymmetry gives equality
-- ==========================================

-- Two elements of a partial order are equal once each is below the other.
example (a b : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b :=
  le_antisymm h₁ h₂

-- A `calc` chain is often more readable than nested `le_trans` calls:
-- `min a b` reaches `max a b` through the intermediate point `a`.
example (a b : ℕ) : min a b ≤ max a b := by
  calc
    min a b ≤ a := min_le_left a b
    _ ≤ max a b := le_max_left a b

-- ==========================================
-- Exercise: chain inequalities without `calc`
-- ==========================================

-- Exercise: prove `min a b ≤ max a b` using `le_trans` directly.
-- Solution: chain `min_le_left a b` with `le_max_left a b`.
example (a b : ℕ) : min a b ≤ max a b := by
  exact le_trans (min_le_left a b) (le_max_left a b)
