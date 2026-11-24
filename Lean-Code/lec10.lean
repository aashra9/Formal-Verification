import Mathlib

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
