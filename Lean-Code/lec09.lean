import Aesop
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Nat

-- ==========================================
-- Lecture 9: Tactics and Proof Automation
-- ==========================================

/- `have` introduces a named subgoal. -/
theorem have_example (a b : ℕ) : a + b = b + a := by
  have h : a + b = b + a := by
    rw [add_comm]
  exact h

/-- A completed proof: `simp` rewrites `a + 0` to `a`. -/
theorem add_zero_proved (a : ℕ) : a + 0 = a := by simp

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

-- ==========================================
-- Worked example 1: `simp` uses lemmas and hypotheses
-- ==========================================

-- `simp` repeatedly rewrites with tagged lemmas, so identities such as
-- `xs ++ [] = xs` and hypotheses such as `h : n = 3` need no manual `rw`.
example (xs : List ℕ) : xs ++ [] = xs := by simp
example (n : ℕ) (h : n = 3) : n + 1 = 4 := by simp [h]

-- ==========================================
-- Worked example 2: `omega` versus `linarith`
-- ==========================================

-- Both tactics solve linear arithmetic. `omega` works directly over `ℕ`
-- (and handles divisibility), while `linarith` works over ordered rings.
-- The same goal is solved twice below: first with `omega`, then `linarith`.
example (n : ℕ) (h : n + 3 = 7) : n = 4 := by omega
example (n : ℕ) (h : n + 3 = 7) : n = 4 := by linarith

-- Subtraction is awkward in `ℕ`, but `linarith` handles it over `ℤ`.
example (x y : ℤ) (h : x + 5 = y) : y - x = 5 := by linarith

-- `omega` also solves goals with natural-number subtraction: here the
-- hypothesis determines `n`, hence `n + 4`.
example (n : ℕ) (h : n + 3 = 7) : n + 4 = 8 := by omega

-- ==========================================
-- Worked example 3: polynomial identities with `ring`
-- ==========================================

-- `ring` normalizes both sides as polynomials and compares coefficients.
-- Unlike `linarith`, it can multiply variables together.
example (x y : ℤ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring
example (x y : ℚ) : (x + y) * (x - y) = x^2 - y^2 := by ring

-- ==========================================
-- Worked example 4: propositional goals with `aesop`
-- ==========================================

-- `aesop` searches forward from hypotheses and applies constructive rules,
-- which makes short work of implication chains and conjunctions.
example (P Q R : Prop) (hPQ : P → Q) (hQR : Q → R) (hP : P) : R := by aesop
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by aesop

-- For set equalities, first use `ext`; `aesop` then unfolds membership and
-- uses the subset hypothesis pointwise.
example (s t : Set ℕ) (hst : s ⊆ t) : s ∩ t = s := by
  ext x
  aesop

-- ==========================================
-- Exercise: choose the right tactic
-- ==========================================

-- Exercise: prove `n + 0 = n` using `omega` instead of `simp`.
-- Solution: `omega` recognizes the identity as linear arithmetic.
example (n : ℕ) : n + 0 = n := by omega
