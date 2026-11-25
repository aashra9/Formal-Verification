import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Ring

-- ==========================================
-- Lecture 10: Sums, Cardinality, and Proof-Carrying Data
-- ==========================================

-- Twice the sum of the first `n` naturals: 2 * (0 + 1 + ... + (n-1)) = n * (n - 1).
-- Mathlib already proves this as `Finset.sum_range_id_mul_two`.
theorem sum_range_doubled (n : ℕ) :
    2 * Finset.sum (Finset.range n) (fun k => k) = n * (n - 1) := by
  simpa [mul_comm] using Finset.sum_range_id_mul_two n

-- Finite sets and cardinality.
#eval (Finset.card (Finset.filter (fun n => n % 2 = 0) (Finset.range 10)))

-- A structure bundling data together with a proof of a property.
structure EvenNat where
  val : ℕ
  prop : val % 2 = 0

def half (e : EvenNat) : ℕ := e.val / 2

#eval half { val := 6, prop := by decide }

-- ==========================================
-- Worked example 1: finite sums by induction
-- ==========================================

-- `Finset.sum_range_succ` splits `range (n+1)` into `range n` plus the last
-- term. The induction hypothesis turns the goal into a polynomial identity,
-- which `ring` solves even over the semiring ℕ.
example (n : ℕ) : Finset.sum (Finset.range n) (fun k => 2 * k + 1) = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

-- Mathlib already has the classic formula for the sum of `0, ..., n-1`;
-- combined with the theorem above, this is the standard closed form.
example (n : ℕ) : Finset.sum (Finset.range n) (fun k => k) = n * (n - 1) / 2 := by
  exact Finset.sum_range_id n

-- ==========================================
-- Worked example 2: cardinality and concrete sums
-- ==========================================

-- `card` counts the elements of a finset, and `simp` knows that `range n`
-- contains exactly `n` elements.
example (n : ℕ) : (Finset.range (n + 1)).card = n + 1 := by simp

-- For a concrete finite set, `decide` computes the filtered cardinality and
-- `norm_num` computes the sum.
example : (Finset.filter (fun k => k % 2 = 0) (Finset.range 10)).card = 5 := by decide
example : Finset.sum (Finset.range 5) (fun k => 2 * k) = 20 := by norm_num

-- ==========================================
-- Worked example 3: using the proof stored in `EvenNat`
-- ==========================================

namespace Lec10Examples

-- `EvenNat.prop` is an invariant available to every proof about an `EvenNat`.
-- `Nat.mod_add_div` relates remainder and quotient, so after rewriting with
-- `e.prop`, `omega` proves that doubling `half` recovers the original value.
example (e : EvenNat) : 2 * half e = e.val := by
  have h := Nat.mod_add_div e.val 2
  rw [e.prop] at h
  dsimp [half]
  omega

-- Constructing an `EvenNat` requires the proof as well as the number.
-- For `2 * n` the remainder is zero by arithmetic, and `omega` supplies it.
example (n : ℕ) : half ⟨2 * n, by omega⟩ = n := by
  dsimp [half]
  omega

-- When incrementing an even number by 2, `simp` already reduces
-- `(val + 2) % 2` using the stored proof `e.prop`.
def incrementEven (e : EvenNat) : EvenNat :=
  ⟨e.val + 2, by simp [e.prop]⟩

example (e : EvenNat) : (incrementEven e).val = e.val + 2 := rfl

end Lec10Examples

-- ==========================================
-- Exercise: evaluate `half` on a literal
-- ==========================================

-- Exercise: prove `half ⟨4, by decide⟩ = 2`.
-- Solution: division computes, so the goal is true by `rfl`.
example : half ⟨4, by decide⟩ = 2 := by rfl
