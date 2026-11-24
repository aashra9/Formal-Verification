import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic


-- ==========================================
-- Lesson 1
-- ==========================================

/- 
  1: We can evaluate an expression using `#eval`.
-/

#eval 2 + 2            -- Evaluates to 4
#eval "Hello, Lean!"   -- Evaluates to "Hello, Lean!"
#eval 1+1
#eval "hello".append " world"
#eval if 2 > 2 then "the universe has a problem" else "everything is ok"
#eval Nat.Prime 1013


/-
  2: We can check the type of an expression using `#check`
-/
#check 42              -- 42 : Nat (Natural Numbers)
#check "42"            -- "42" : String
#check true            -- true : Bool
#check (2 + 2 = 4)     -- 2 + 2 = 4 : Prop (A Proposition)
#check ∀ x , x < 0     -- Another proposition
#check fun x => x+1    -- fun x => x + 1 : Nat → Nat
#check ℕ -- the type of natural numbers
#check ℤ -- integers type (ℤ is a special symbol typed by \Z )
#check ℚ -- rationals 
#check ℝ  -- real numbers 
#check bool
#check ∀ x y z n : ℕ, n > 2 → x * y * z ≠ 0 → x^n + y^n ≠ z^n 
#check rfl  



/- 
  3: We can define functions using `def`.
-/

-- A simple function that adds 1 to a natural number:
def addOne (n : Nat) : Nat :=
  n + 1

#eval addOne 5         -- Evaluates to 6



/-
  4: We can write theorems and proofs
-/
theorem nice_result (p : Prop) : p → p := by
  intro h
  exact h
  -- Here nice_result is the name of theorem
  -- `(p : Prop)` is an assumption that p is a true or false statement
  --  `p → p` is the actual theorem
  --  := by  delineates the theorem from the proof
  --  `intro h` means extract the hypothesis of our statement, which is `p` in this case and call it `h`
/-
How do we read this: 
The statement p -> p is a proposition which we call nice_result.
-/

theorem consequent_result : True → True := by
  apply nice_result


example (a b c d : ℕ) : (a + b) * (c + d) = (a + b) * (c + d) := by rfl
example : 2 + 3 = 5 := by rfl 

example (x : ℕ) : 0 + x = x := by
  induction x with
  | zero =>
    -- Base case: 0 + 0 = 0
    rfl
  | succ n ih =>
    -- Inductive step: assume `ih : 0 + n = n`, prove `0 + (n + 1) = n + 1`
    rw [Nat.add_succ, ih]

#check Nat.add

example (x : ℕ) : 0 + x = x := by
  simp

example (m n : ℕ) (h₁ : m + 1 = 7) (h₂ : n = m) : 
  n + 1 = 7 := by
  -- we want to prove that `n + 1 = 7`. Since we know that `n = m` we need to replace `n` by `m` in the goal. Then we use hypothesis `h₁`. 
  rw [h₂] -- replaces `n` by `m` in the goal.
  exact h₁ -- use the hypothesis `h₁` to finish the proof.



/- 
  5: Your First Formal Proofs (Tactic Mode)
  In Lean, proofs are constructed using "tactics".
  `by` starts tactic mode, where you give step-by-step commands.
-/


-- Proof 1: Reflexivity (`rfl`)
-- Use `rfl` when both sides of an equality are definitionally equal.
theorem simple_equality : 2 + 2 = 4 := by
  rfl

-- Proof 2: Implication and `intro`
-- To prove `P → Q` (P implies Q), assume `P` using `intro h`.
theorem impl_self (P : Prop) : P → P := by
  intro hP   -- Assume P holds, and name this hypothesis `hP`
  exact hP   -- The goal is now `P`, which we have as `hP`

-- Proof 3: Working with Conjunction (`And` / `∧`)
-- Use `cases` to split an `AND` hypothesis, and `constructor` to split an `AND` goal.
theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h with
  | intro hP hQ =>
    constructor
    · exact hQ
    · exact hP



/- 
  SECTION 4: Proving Equality with Natural Numbers
  Using basic rewriting (`rw`).
-/

theorem add_zero_example (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]



#print Nat -- constructors:
           -- ℕ.zero : ℕ
           -- ℕ.succ : ℕ → ℕ


variable (p q r s : Prop)

#check ¬p               -- not p
#check p ∨ q            -- p or q
#check p ∧ q            -- p and q
#check p → q            -- p implies q
#check p ↔ q            -- p if and only if q
#check True
#check False





