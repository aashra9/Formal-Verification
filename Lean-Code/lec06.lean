import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- ==========================================
-- Lecture 6: Quotients
-- ==========================================

namespace Lec06Examples

-- A quotient identifies elements that are equivalent under an equivalence relation.
-- In Mathlib this is bundled as a `Setoid` (a relation plus proofs that it is an
-- equivalence relation).
def sameParity : Setoid Nat :=
  { r := fun a b => a % 2 = b % 2
  , iseqv := ⟨
      by intro a; rfl,
      by intro a b h; exact Eq.symm h,
      by intro a b c h₁ h₂; exact Eq.trans h₁ h₂
    ⟩ }

-- `Parity` is the quotient of `ℕ` by `sameParity`: two classes, even and odd.
def Parity := Quotient sameParity

-- `0` and `2` have the same parity, so they represent the same quotient element.
example : Quotient.mk sameParity 0 = Quotient.mk sameParity 2 := by
  have h : sameParity.r 0 2 := by rfl
  exact Quotient.sound h

-- `0` and `1` do not have the same parity, so they represent different elements.
example : Quotient.mk sameParity 0 ≠ Quotient.mk sameParity 1 := by
  intro h
  have h₁ : (0 : Nat) % 2 = 1 % 2 := Quotient.exact h
  norm_num at h₁

-- `ZMod n` is the standard-library quotient of `ℤ` modulo `n`.
#check (ZMod 5 : Type)
#eval ((3 : ZMod 5) + (4 : ZMod 5))  -- 2 : ZMod 5
#eval ((3 : ZMod 5) * (4 : ZMod 5))  -- 2 : ZMod 5

-- ==========================================
-- Worked examples: quotients and ZMod
-- ==========================================

-- The quotient API has three basic tools: `sound` turns a related pair into an
-- equality of classes, `exact` goes back, and `inductionOn` proves a property
-- of every class by proving it for one representative.
#check Quotient.sound
#check Quotient.exact
#check Quotient.inductionOn
#check Quotient.lift

-- 1. The `iseqv` field of a `Setoid` stores reflexivity, symmetry and
--    transitivity.  The projection `.trans` is a convenient shorthand.
theorem sameParity_transitive {a b c : Nat}
    (h₁ : sameParity.r a b) (h₂ : sameParity.r b c) : sameParity.r a c :=
  sameParity.trans h₁ h₂

-- 2. Every parity class has a representative `0` or `1`.  `inductionOn`
--    replaces an arbitrary class by an arbitrary natural number; the `odd`
--    branch uses `n % 2 < 2` to conclude `n % 2 = 1`.
theorem parity_rep (p : Parity) :
    p = Quotient.mk sameParity 0 ∨ p = Quotient.mk sameParity 1 := by
  refine Quotient.inductionOn p ?_
  intro n
  by_cases h : n % 2 = 0
  · left
    exact Quotient.sound (show sameParity.r n 0 from h)
  · right
    apply Quotient.sound
    change n % 2 = 1 % 2
    have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
    omega

-- 3. `Quotient.lift` defines a function out of a quotient.  Its second argument
--    is the well-definedness proof: equivalent representatives must be sent to
--    equal outputs.  Here the boolean "is odd?" only depends on `n % 2`.
def isOddQuotient : Parity → Bool :=
  Quotient.lift (fun n : Nat => decide (n % 2 = 1)) (by
    intro a b h
    change a % 2 = b % 2 at h
    simp [h])

theorem isOddQuotient_mk (n : Nat) :
    isOddQuotient (Quotient.mk sameParity n) = decide (n % 2 = 1) := rfl

#eval isOddQuotient (Quotient.mk sameParity 4)  -- false
#eval isOddQuotient (Quotient.mk sameParity 3)  -- true

-- Exercise: show that adding an even number does not change a parity class.
-- Hint: apply `Quotient.sound` and simplify `(n + 2) % 2` with `simp`.
theorem mk_add_two (n : Nat) :
    Quotient.mk sameParity (n + 2) = Quotient.mk sameParity n := by
  apply Quotient.sound
  change (n + 2) % 2 = n % 2
  simp

-- 4. `ZMod n` is Mathlib's quotient of the integers modulo `n`.  Polynomial
--    identities are handled by `ring`, while closed numeral calculations are
--    small enough for `decide` to compute directly.
theorem zmod_arithmetic (x : ZMod 7) :
    (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 ∧
      (3 : ZMod 5) + 4 = 2 ∧ (3 : ZMod 5) * 4 = 2 ∧ (5 : ZMod 5) = 0 := by
  constructor
  · ring
  · constructor
    · decide
    · constructor <;> decide

end Lec06Examples
