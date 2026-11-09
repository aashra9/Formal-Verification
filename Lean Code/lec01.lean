-- ==========================================
-- My First Lean 4 File: A Learner's Guide
-- ==========================================

/- 
  SECTION 1: Evaluation and Basic Types
  Lean can evaluate expressions using `#eval` 
  and check their types using `#check`.
-/

#eval 2 + 2            -- Evaluates to 4
#eval "Hello, Lean!"   -- Evaluates to "Hello, Lean!"

#check 42              -- 42 : Nat (Natural Numbers: 0, 1, 2, ...)
#check true            -- true : Bool
#check (2 + 2 = 4)     -- 2 + 2 = 4 : Prop (A Proposition)


/- 
  SECTION 2: Writing Functions
  Functions are defined using `def`.
-/

-- A simple function that adds 1 to a natural number:
def addOne (n : Nat) : Nat :=
  n + 1

#eval addOne 5         -- Evaluates to 6


/- 
  SECTION 3: Your First Formal Proofs (Tactic Mode)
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


