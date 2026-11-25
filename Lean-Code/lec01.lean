import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
#check Bool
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
  intro hypothesis
  cases hypothesis with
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



-- ==========================================
-- Worked examples: definitions, logic, induction, and rewriting
-- ==========================================

namespace Lec01Examples

/-
  1. Definitions compute.  A `def` unfolds during evaluation (`#eval`) and
     during definitional equality checks (`rfl`), so `double 7 = 14` needs
     no theorem: both sides reduce to the same numeral.
-/
def double (n : ℕ) : ℕ := n + n

#eval double 7         -- Evaluates to 14

example : double 7 = 14 := by rfl

example (n : ℕ) : double n = n + n := by rfl

/-
  2. Propositions and connectives.  Build `∧` with `constructor` (or the
     pair syntax `⟨..., ...⟩`), build `∨` with `Or.inl`/`Or.inr`, and take
     them apart with `rcases`.  An `↔` proof has two directions.
-/
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  rcases h with ⟨hP, hQ⟩
  exact ⟨hQ, hP⟩

example (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h
  rcases h with hP | hQ
  · exact Or.inr hP
  · exact Or.inl hQ

example (P : Prop) : ¬ (P ∧ ¬ P) := by
  intro h
  exact h.2 h.1

example (P Q : Prop) : (P ∧ Q) ↔ (Q ∧ P) := by
  constructor
  · intro h
    rcases h with ⟨hP, hQ⟩
    exact ⟨hQ, hP⟩
  · intro h
    rcases h with ⟨hQ, hP⟩
    exact ⟨hP, hQ⟩

/-
  3. Induction.  `induction n with` creates a base case (`zero`) and a step
     case (`succ n ih`), where `ih` is exactly the claim for `n`.  We prove
     the sum formula `2 * (1 + ... + n) = n * (n + 1)` without division.
-/
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 10         -- Evaluates to 55

example (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumTo]
      calc
        2 * (sumTo n + (n + 1)) = 2 * sumTo n + 2 * (n + 1) := by ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
        _ = (n + 1) * ((n + 1) + 1) := by ring

/-
  4. Rewriting and `calc`.  `rw [h]` replaces the left side of `h` by the
     right side; `← h` goes the other way.  A `calc` chain records each
     equality separately so the proof reads like a hand calculation.
-/
example (a b c : ℕ) : (a + b) + c = a + (b + c) := by
  calc
    (a + b) + c = a + (b + c) := by rw [Nat.add_assoc]

example (n m : ℕ) (h : n = m) : double n = double m := by
  rw [h]

example (n : ℕ) : sumTo (n + 1) = sumTo n + (n + 1) := by
  rw [sumTo]

/-
  Exercise: prove `double (m + n) = double m + double n`.
  Hint: unfold `double`, then let `ring` normalise both sides.

  Worked solution:
-/
example (m n : ℕ) : double (m + n) = double m + double n := by
  unfold double
  ring

end Lec01Examples





