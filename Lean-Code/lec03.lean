import Mathlib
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
