import Mathlib.Data.Nat.Basic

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

-- ==========================================
-- Worked examples: recursion and induction
-- ==========================================

-- Each inductive type comes with a recursor: to define or prove something for
-- every `MyNat`, handle `zero` and `succ` separately; likewise for `MyList`.
#check MyNat.rec
#check MyNat.recOn
#check MyList.rec

namespace Lec04Examples

-- 1. `myAdd` recurses on its first argument.  The `zero` case is definitional,
--    while the `succ` case needs the induction hypothesis for the predecessor.
theorem myAdd_zero_right (n : MyNat) : myAdd n MyNat.zero = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [myAdd, ih]

-- 2. Induct on the first argument again: unfolding `myAdd` there exposes
--    exactly the associativity statement given by the induction hypothesis.
theorem myAdd_assoc (a b c : MyNat) :
    myAdd (myAdd a b) c = myAdd a (myAdd b c) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp [myAdd, ih]

-- 3. List append is defined by recursion on its first argument, so its proofs
--    have the same shape as proofs about `myAdd`.
def myAppend : MyList → MyList → MyList
  | MyList.nil, ys => ys
  | MyList.cons x xs, ys => MyList.cons x (myAppend xs ys)

theorem myAppend_assoc (xs ys zs : MyList) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [myAppend, ih]

-- 4. An induction on `xs` reduces the length/append statement to arithmetic:
--    `1 + (myLength xs + myLength ys) = (1 + myLength xs) + myLength ys`.
theorem myLength_append (xs ys : MyList) :
    myLength (myAppend xs ys) = myLength xs + myLength ys := by
  induction xs with
  | nil => simp [myAppend, myLength]
  | cons x xs ih =>
      simp [myAppend, myLength, ih, Nat.add_assoc]

-- Exercise: prove commutativity of `myAdd`.
-- Hint: first prove, by induction on `a`, that adding a successor on the right
-- is the successor of the sum; then induce on `b` and use a `calc` chain.
theorem myAdd_comm (a b : MyNat) : myAdd a b = myAdd b a := by
  have hsucc : ∀ a b : MyNat, myAdd a (MyNat.succ b) = MyNat.succ (myAdd a b) := by
    intro a b
    induction a with
    | zero => rfl
    | succ a ih => simp [myAdd, ih]
  induction b with
  | zero =>
      simpa [myAdd] using myAdd_zero_right a
  | succ b ih =>
      calc
        myAdd a (MyNat.succ b) = MyNat.succ (myAdd a b) := hsucc a b
        _ = MyNat.succ (myAdd b a) := by rw [ih]
        _ = myAdd (MyNat.succ b) a := rfl

end Lec04Examples
