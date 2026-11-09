import Mathlib
open Nat

-- ==========================================
-- Lecture 9: Tactics and Proof Automation
-- ==========================================

/- `have` introduces a named subgoal. -/
theorem have_example (a b : ℕ) : a + b = b + a := by
  have h : a + b = b + a := by
    rw [add_comm]
  exact h

/-- `sorry` marks an incomplete proof; use it as a placeholder while sketching. -/
theorem sorry_example (a : ℕ) : a + 0 = a := by sorry

/-- `decide` solves decidable goals by computation. -/
example : 2 + 2 = 4 := by decide
example : (true : Bool) = true := by decide

/-- `norm_num` normalizes numeric expressions. -/
example : 2 * 3 + 1 = 7 := by norm_num

/-- `simp` simplifies the goal using lemmas and hypotheses. -/
example (n : ℕ) : n + 0 = n := by simp

/-- `rw` rewrites the goal using an equality. -/
example (a b c : ℕ) (h : a = b) : a + c = b + c := by
  rw [h]

/-- `a ≤ b ∨ b ≤ a` follows from the total order on `Nat`. -/
example (a b : ℕ) : a ≤ b ∨ b ≤ a := by apply Nat.le_total
