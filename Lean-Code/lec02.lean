import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- ==========================================
-- Lecture 2: Divisibility, Primes, Coprimality, Irrationality
-- ==========================================

-- Helper: if 2 divides m^2, then 2 divides m
lemma two_dvd_of_two_dvd_sq {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [sq, Nat.prime_two.dvd_mul] at h
  cases h <;> assumption

-- Main theorem: no coprime natural numbers satisfy m^2 = 2 * n^2
theorem no_coprime_sq_eq_two_mul_sq {m n : ℕ} (h_coprime : m.Coprime n) :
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


  /-
  Add more examples.
  -/

-- ==========================================
-- Worked examples: divisibility, primes, coprimality, irrationality
-- ==========================================

namespace Lec02Examples

/-
  1. Divisibility.  `a ∣ b` means "there is a `k` with `b = a * k`".
     `rcases` unpacks the witness, and transitivity is proved by
     multiplying the two witnesses together.
-/
example {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  rcases hab with ⟨k, rfl⟩
  rcases hbc with ⟨l, rfl⟩
  exact ⟨k * l, by ring⟩

example {a b : ℕ} (hab : a ∣ b) : a ∣ b * 7 := by
  rcases hab with ⟨k, rfl⟩
  exact ⟨k * 7, by ring⟩

/-
  2. Primes.  `Nat.Prime p` packages "p is at least 2" with Euclid's
     lemma: a prime dividing a product must divide one of the factors.
     Here `hp.dvd_mul.mp` applies that lemma, which underlies the key
     step of the irrationality proof above.
-/
example : Nat.Prime 2 := Nat.prime_two

example : ¬ Nat.Prime 1 := Nat.not_prime_one

example {p m n : ℕ} (hp : Nat.Prime p) (h : p ∣ m * n) : p ∣ m ∨ p ∣ n :=
  hp.dvd_mul.mp h

/-
  3. Coprimality.  `m.Coprime n` is notation for `m.gcd n = 1`.
     It is symmetric, and every common divisor of coprime numbers
     divides their gcd, hence divides 1 and must itself be 1.
-/
example : Nat.Coprime 8 15 := by decide

example {m n : ℕ} (h : m.Coprime n) : n.Coprime m := h.symm

example {m n d : ℕ} (h : m.Coprime n) (hdm : d ∣ m) (hdn : d ∣ n) : d = 1 := by
  have hd : d ∣ m.gcd n := Nat.dvd_gcd hdm hdn
  rw [h] at hd
  exact Nat.dvd_one.mp hd

/-
  4. Toward irrationality of `sqrt 2`.  The theorem above rules out coprime
     solutions of `m^2 = 2 * n^2`.  Consequently any such equation forces
     a common factor, contradicting coprimality.
-/
example {m n : ℕ} (h : m ^ 2 = 2 * n ^ 2) : ¬ Nat.Coprime m n := by
  intro hcop
  exact no_coprime_sq_eq_two_mul_sq hcop h

example : ¬ ∃ m n : ℕ, Nat.Coprime m n ∧ m ^ 2 = 2 * n ^ 2 := by
  rintro ⟨m, n, hcop, hEq⟩
  exact no_coprime_sq_eq_two_mul_sq hcop hEq

/-
  Exercise: show that if `m.Coprime n` and `m ∣ n`, then `m = 1`.

  Worked solution: `m` is a common divisor of `m` and `n`, so it divides
  their gcd, which coprimality identifies with 1.
-/
example {m n : ℕ} (h : m.Coprime n) (hdiv : m ∣ n) : m = 1 := by
  have hm : m ∣ m.gcd n := Nat.dvd_gcd (dvd_refl m) hdiv
  rw [h] at hm
  exact Nat.dvd_one.mp hm

end Lec02Examples
