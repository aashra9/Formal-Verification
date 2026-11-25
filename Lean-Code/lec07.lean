import Aesop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open Set
open Function

namespace Lec07Examples

-- ==========================================
-- Lecture 7: Sets, Functions, and Relations
-- ==========================================

-- A set is a predicate; membership is written `a ∈ s`.
def evens : Set ℕ := {n : ℕ | n % 2 = 0}

example : (4 : ℕ) ∈ evens := by norm_num [evens]
example : (5 : ℕ) ∉ evens := by norm_num [evens]

-- Two sets are equal iff they have the same elements (extensionality).
theorem setEq (s t : Set ℕ) : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t :=
  Set.ext_iff

-- Union and intersection.
example : evens ∪ {1} = {n : ℕ | n % 2 = 0 ∨ n = 1} := by
  ext x
  simp [evens]
  tauto

-- Functions: injective, surjective, bijective.
def double : ℕ → ℕ := fun n => 2 * n

example : Function.Injective double := by
  intro a b h
  have : 2 * a = 2 * b := by simpa [double] using h
  have : a = b := by linarith
  exact this

example : ¬ Function.Surjective double := by
  intro h
  have := h 1
  rcases this with ⟨n, hn⟩
  have : 2 * n = 1 := by exact hn
  omega

-- `Finset` is a finite set with computable operations.
#eval (Finset.range 5)
#eval (Finset.filter (fun n => n % 2 = 0) (Finset.range 5))
#eval (Finset.sum (Finset.range 5) (fun n => n))

-- ==========================================
-- Worked example 1: `ext` turns set equality into membership
-- ==========================================

-- After `ext x`, both sides are propositions about `x`, so a propositional
-- tactic can finish. Here union distributes over intersection.
example (s t u : Set ℕ) : (s ∪ t) ∩ u = (s ∩ u) ∪ (t ∩ u) := by
  ext x
  aesop

-- ==========================================
-- Worked example 2: proving inclusions by `intro` and `simp`
-- ==========================================

-- To prove `s ⊆ t`, introduce an arbitrary element and prove its membership
-- in `t`. `simp [evens] at hn ⊢` unfolds the definition on both sides; `tauto`
-- then handles the order of the two disjuncts.
example : evens ∪ {1} ⊆ {n : ℕ | n % 2 = 0 ∨ n = 1} := by
  intro n hn
  simp [evens] at hn ⊢
  tauto

example : {n : ℕ | n % 2 = 0 ∨ n = 1} ⊆ evens ∪ {1} := by
  intro n hn
  simp [evens] at hn ⊢
  tauto

-- Together these two inclusions could also be packaged with
-- `Set.Subset.antisymm` to recover the set equality proved above.

-- ==========================================
-- Worked example 3: injective, surjective, and composition
-- ==========================================

-- Injectivity: introduce two arguments and their images' equality. `simpa`
-- first unfolds the function application, then `omega` cancels the `+ 3`.
example : Function.Injective (fun n : ℕ => n + 3) := by
  intro a b h
  have h' : a + 3 = b + 3 := by simpa using h
  omega

-- Surjectivity: for every target `n`, exhibit a preimage (here `n` itself).
example : Function.Surjective (fun n : ℕ => n) := by
  intro n
  exact ⟨n, rfl⟩

-- A reusable theorem. Composition of injective maps is injective: apply the
-- injectivity of `g` first, then that of `f`.  The namespace gives the name a
-- qualified form and avoids collisions with other lecture files.
theorem injective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro x y h
  exact hf (hg h)

-- ==========================================
-- Worked example 4: relations and finite sets
-- ==========================================

-- A relation is a two-argument predicate. `sameParity` is reflexive,
-- symmetric and transitive, hence an equivalence relation.
def sameParity (a b : ℕ) : Prop := a % 2 = b % 2

example (a : ℕ) : sameParity a a := by rfl
example (a b : ℕ) (h : sameParity a b) : sameParity b a := h.symm
example (a b c : ℕ) (h₁ : sameParity a b) (h₂ : sameParity b c) : sameParity a c :=
  h₁.trans h₂

example : Equivalence sameParity :=
  ⟨by intro a; rfl, by intro a b h; exact h.symm, by intro a b c h₁ h₂; exact h₁.trans h₂⟩

-- Finsets are concrete lists without duplicates, so equality of finite
-- filters is decidable and `decide` simply computes both sides.
example : {k ∈ Finset.range 6 | k % 2 = 0} = ({0, 2, 4} : Finset ℕ) := by
  decide

-- `simp` knows the cardinality of `Finset.range n`; `decide` again computes
-- the cardinality of a concrete filtered range.
example (n : ℕ) : (Finset.range n).card = n := by simp
example : (Finset.filter (fun k => k % 2 = 0) (Finset.range 10)).card = 5 := by decide

-- ==========================================
-- Exercise: describe a union without set-builder notation
-- ==========================================

-- Exercise: show `{n | n < 3} ∪ {3} = {n | n ≤ 3}`.
-- Hint: use `ext n`, unfold membership with `simp`, then let `omega` compare
-- the resulting inequalities. Worked solution:
example : {n : ℕ | n < 3} ∪ {3} = {n : ℕ | n ≤ 3} := by
  ext n
  simp
  omega

end Lec07Examples
