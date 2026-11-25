import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Reflection -- or Mathlib.GroupTheory.Perm.Fin
open Equiv

/-- The set of descent indices `i` of `σ : Perm (Fin n)` where `σ i > σ (i + 1)`. -/
def descentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) =>
    σ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ > σ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

/-- The number of descents `des(σ)` of a permutation `σ : Perm (Fin n)`. -/
def descents {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (descentSet σ).card

/-- The Eulerian number `A(n, k)` defined as the number of permutations in `Perm (Fin n)`
    with exactly `k` descents. -/
def eulerian (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Perm (Fin n))).filter fun σ => descents σ = k).card


/-- The reversal of a permutation `σ : Perm (Fin n)`,
mapping `i` to `σ (Fin.rev i)`.
In one-line notation
`[σ(0), ..., σ(n-1)]`, this produces `[σ(n-1), ..., σ(0)]`. -/
def reversePerm {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin n) :=
  σ * Fin.revPerm


@[simp]
lemma reversePerm_apply {m : ℕ} (σ : Perm (Fin m)) (i : Fin m) :
    reversePerm σ i = σ (Fin.rev i) := by
  simp [reversePerm, Perm.mul_apply]
