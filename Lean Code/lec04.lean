import Mathlib
open Nat

-- ==========================================
-- Lecture 4: Inductive Types and Induction
-- ==========================================

/--
An inductive type is defined by listing its constructors.
Every value of the type is built from those constructors, which is what makes
recursive definitions and proofs by induction possible.
-/

/- A home-grown copy of the natural numbers. -/
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

/-- Addition defined by recursion on the first argument. -/
def myAdd : MyNat → MyNat → MyNat
  | MyNat.zero, n => n
  | MyNat.succ m, n => MyNat.succ (myAdd m n)

#eval myAdd (MyNat.succ (MyNat.succ MyNat.zero)) (MyNat.succ MyNat.zero)

/- Lists of natural numbers. -/
inductive MyList where
  | nil : MyList
  | cons : Nat → MyList → MyList

def myLength : MyList → Nat
  | MyList.nil => 0
  | MyList.cons _ xs => 1 + myLength xs

#eval myLength (MyList.cons 1 (MyList.cons 2 (MyList.cons 3 MyList.nil)))

/-- Proof by induction on `Nat`. -/
theorem my_add_zero (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp
