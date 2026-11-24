import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped Classical

namespace FiniteMatroids

variable {X : Type*}

/-- A minimal finite-matroid interface sufficient for basis equicardinality. -/
structure FiniteMatroid (X : Type*) where
  isBasis : Set X → Prop
  finiteBasis : ∀ {A : Set X}, isBasis A → A.Finite
  basisExchange :
    ∀ {A B : Set X}, isBasis A → isBasis B → ∀ x ∈ A \ B, ∃ y, y ∈ B \ A ∧ isBasis ((A \ {x}) ∪ {y})

theorem FiniteMatroid.diffFinite (M : FiniteMatroid X) {A B : Set X}
    (hA : M.isBasis A) (_hB : M.isBasis B) : (A \ B).Finite :=
  (M.finiteBasis hA).subset fun _ hx => hx.1

/-- Swapping an element `x ∈ S` for an element `y ∉ S` preserves the cardinality of a finite set. -/
lemma card_swap_eq {S : Set X} (hS : S.Finite) {x y : X} (hx : x ∈ S) (hy : y ∉ S)
    (hS' : ((S \ {x}) ∪ {y}).Finite) :
    hS'.toFinset.card = hS.toFinset.card := by
  have heq : hS'.toFinset = insert y (hS.toFinset.erase x) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_erase]
    tauto
  have hy_not_mem : y ∉ hS.toFinset.erase x := by
    simp [Set.Finite.mem_toFinset, hy]
  rw [heq, Finset.card_insert_of_notMem hy_not_mem]
  exact Finset.card_erase_add_one (by simp [Set.Finite.mem_toFinset, hx])


/-- Swapping `x ∈ A \ B` for `y ∈ B` reduces the size of the set difference with `B` by 1. -/
lemma card_diff_swap_eq {A B : Set X} {x y : X} (hy : y ∈ B)
    (hAB : (A \ B).Finite) (hA'B : (((A \ {x}) ∪ {y}) \ B).Finite) :
    hA'B.toFinset.card = (hAB.toFinset.erase x).card := by
  congr 1
  ext z
  simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Finset.mem_erase]
  aesop

lemma basis_card_le_aux (M : FiniteMatroid X) (n : ℕ) :
    ∀ (A B : Set X) (hA : M.isBasis A) (hB : M.isBasis B),
      ((M.diffFinite hA hB).toFinset).card = n →
        ((M.finiteBasis hA).toFinset).card ≤ ((M.finiteBasis hB).toFinset).card := by
  induction n with
  | zero =>
      intro A B hA hB hdiff
      apply Finset.card_le_card
      intro x hx
      have hempty : (M.diffFinite hA hB).toFinset = ∅ := Finset.card_eq_zero.mp hdiff
      simp only [Set.Finite.mem_toFinset, Finset.eq_empty_iff_forall_notMem] at hx hempty ⊢
      by_contra hxB
      exact hempty x ⟨hx, hxB⟩

  | succ k ih =>
      intro A B hA hB hdiff
      let diffAB := (M.diffFinite hA hB).toFinset

      -- 1. Pick x ∈ A \ B and swap it with some y ∈ B \ A to form a new basis A'
      obtain ⟨x, hx_fin⟩ := Finset.card_pos.mp (by dsimp [diffAB]; omega : 0 < diffAB.card)
      have hx : x ∈ A \ B := (M.diffFinite hA hB).mem_toFinset.mp hx_fin
      obtain ⟨y, hy, hA'⟩ := M.basisExchange hA hB x hx

      -- 2. Swapping preserves basis size: |A| = |A'|
      have hcard_eq : (M.finiteBasis hA').toFinset.card = (M.finiteBasis hA).toFinset.card :=
        card_swap_eq (M.finiteBasis hA) hx.1 hy.2 (M.finiteBasis hA')

      -- 3. Swapping reduces the difference with B by 1: |A' \ B| = k
      have hdiff_card : (M.diffFinite hA' hB).toFinset.card = k := by
        rw [card_diff_swap_eq hy.1 (M.diffFinite hA hB) (M.diffFinite hA' hB),
            Finset.card_erase_of_mem hx_fin, hdiff, Nat.add_sub_cancel]

      -- 4. Apply the induction hypothesis to A' and B
      calc (M.finiteBasis hA).toFinset.card
        _ = (M.finiteBasis hA').toFinset.card := hcard_eq.symm
        _ ≤ (M.finiteBasis hB).toFinset.card  := ih _ B hA' hB hdiff_card

end FiniteMatroids
