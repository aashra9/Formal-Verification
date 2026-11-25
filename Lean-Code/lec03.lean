import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic
open Fin

-- ==========================================
-- Lecture 3: Dependent Types and Subtypes
-- ==========================================

-- A dependent type is a family of types indexed by a value.
-- For each `n : Nat`, the expression `Fin n` is a *different* type:
-- the type of natural numbers strictly less than `n`.
-- A value of `Fin n` bundles a number `k` together with a proof that `k < n`.

-- `Fin 5` contains exactly five elements: `⟨0, _⟩, ⟨1, _⟩, ..., ⟨4, _⟩`.
#check (⟨2, by decide⟩ : Fin 5)
#check (Fin.val (⟨2, by decide⟩ : Fin 5))  -- : Nat, the underlying number
#check (Fin.is_lt (⟨2, by decide⟩ : Fin 5))  -- 2 < 5 : Prop

-- A subtype bundles a value with a proof of a predicate.
#check (⟨3, by decide⟩ : {n : Nat // n < 5})

-- Matrices are dependent functions of two indices: `Matrix m n α = m → n → α`.
#check (Matrix (Fin 2) (Fin 3) Nat : Type)
#check ((fun (i : Fin 2) (j : Fin 3) => i.val + j.val) : Matrix (Fin 2) (Fin 3) Nat)



-- ==========================================
-- Worked examples: Fin, subtypes, dependent functions, matrices
-- ==========================================

namespace Lec03Examples

/-
  1. `Fin n` is the type of natural numbers strictly below `n`.  Every
     element carries its bound as the proof field `isLt`; `by decide`
     supplies such proofs for concrete numbers.
-/
example : (⟨2, by decide⟩ : Fin 5).val = 2 := rfl

example (i : Fin 5) : i.val < 5 := i.isLt

/-
  2. Subtypes `{x : α // p x}` pair a value with a proof of an arbitrary
     predicate.  Unlike `Fin`, the index type stays `ℕ` and the bound
     lives in the proof field `property`.
-/
def PositiveNat := {n : ℕ // 0 < n}

#eval (⟨3, by decide⟩ : PositiveNat).val

example : (⟨3, by decide⟩ : PositiveNat).val = 3 := rfl

example (a b : PositiveNat) : 0 < a.val + b.val := by
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  omega

/-
  3. Dependent functions: the result type may mention the argument.  Here
     `bump n i : Fin (n + 1)` uses `i : Fin n` to build a valid index one
     step beyond `i`; the proof obligation is solved by linear arithmetic.
-/
def bump (n : ℕ) (i : Fin n) : Fin (n + 1) :=
  ⟨i.val + 1, by
    have hi := i.isLt
    omega⟩

example (n : ℕ) (i : Fin n) : (bump n i).val = i.val + 1 := rfl

example (i : Fin 4) : (bump 4 i).val < 5 := (bump 4 i).isLt

/-
  4. Matrices are dependent functions of two indices:
     `Matrix m n α` is notation for `m → n → α`.  Entrywise facts are
     proved by unfolding the function and reasoning about its indices.
-/
def heightMatrix : Matrix (Fin 2) (Fin 3) ℕ :=
  fun i j => i.val + j.val

example (i : Fin 2) (j : Fin 3) : heightMatrix i j = i.val + j.val := rfl

def grid : Matrix (Fin 2) (Fin 2) ℕ := fun i j => i.val + j.val

example : grid 0 1 = 1 := by rfl

example (i j : Fin 2) : grid i j = grid j i := by
  simp [grid, Nat.add_comm]

/-
  Exercise: convert any `i : Fin n` into the subtype `{k : ℕ // k < n}`
  and check that the underlying natural numbers agree.

  Worked solution:
-/
example {n : ℕ} (i : Fin n) : {k : ℕ // k < n} :=
  ⟨i.val, i.isLt⟩

example {n : ℕ} (i : Fin n) :
    (⟨i.val, i.isLt⟩ : {k : ℕ // k < n}).val = i.val := rfl

end Lec03Examples
