import Mathlib.Data.Nat.Prime.Basic
open Nat
open Prime

section

theorem sqrt_two_irrational {a b : ℕ} (co : gcd a b = 1) :
    a^2 ≠ 2 * b^2 := by
  rintro h : a^2 = 2 * b^2
  have : 2 ∣ a^2 := by
    simp [h]
  have : 2 ∣ a :=
    dvd_of_dvd_pow prime_two this
  apply Exists.elim this
  rintro c aeq
  have : 2 * (2 * c^2) = 2 * b^2 := by
    simp [Eq.symm h, aeq]
    simp [pow_succ' _, mul_comm, mul_assoc, mul_left_comm]
  have : 2 * c^2 = b^2 := by
    apply mul_left_cancel₀ _ this
    decide
  have : 2 ∣ b^2 := by
    simp [Eq.symm this]
  have : 2 ∣ b := by
    exact dvd_of_dvd_pow prime_two this
  have : 2 ∣ gcd a b := by
    apply dvd_gcd
    . assumption
    . assumption
  have _ : 2 ∣ (1 : ℕ) := by
    simp [co] at *
  contradiction

end
