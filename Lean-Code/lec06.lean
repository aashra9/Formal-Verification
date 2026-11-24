import Mathlib
import Mathlib.Data.ZMod.Basic

-- ==========================================
-- Lecture 6: Quotients
-- ==========================================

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
