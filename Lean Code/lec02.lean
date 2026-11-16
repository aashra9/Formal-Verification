import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Helper: if 2 divides m^2, then 2 divides m
lemma two_dvd_of_two_dvd_sq {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [sq, Nat.prime_two.dvd_mul] at h
  cases h <;> assumption

-- Main theorem: no coprime natural numbers satisfy m^2 = 2 * n^2
theorem sqrt_two_irrational_nat {m n : ℕ} (h_coprime : m.Coprime n) :
    m ^ 2 ≠ 2 * n ^ 2 := by
  intro h_eq
  -- 1. Show 2 divides m^2, hence 2 divides m
  have hm2 : 2 ∣ m ^ 2 := ⟨n ^ 2, h_eq⟩
  have hm : 2 ∣ m := two_dvd_of_two_dvd_sq hm2
  -- 2. Write m = 2 * k and substitute back to show 2 divides n^2
  rcases hm with ⟨k, rfl⟩
  have hn2 : 2 ∣ n ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
  -- 3. Therefore 2 divides n
  have hn : 2 ∣ n :=
   two_dvd_of_two_dvd_sq hn2
  -- 4. Contradict coprimality since 2 divides gcd(m, n) = 1
  have h_gcd : 2 ∣ (2 * k).gcd n :=
   Nat.dvd_gcd ⟨k, rfl⟩ hn
  rw [h_coprime] at h_gcd
  norm_num at h_gcd
