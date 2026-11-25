import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped Classical

namespace FiniteMatroids.Minimal

variable {X : Type*}

/-- A minimal finite-matroid interface sufficient for basis equicardinality. -/
structure FiniteMatroid (X : Type*) where
  isBasis : Set X → Prop
  finiteBasis : ∀ {A : Set X}, isBasis A → A.Finite
  basisExchange :
    ∀ {A B : Set X}, isBasis A → isBasis B → ∀ x ∈ A \ B, ∃ y, y ∈ B \ A ∧ isBasis ((A \ {x}) ∪ {y})

theorem FiniteMatroid.finite_diff (M : FiniteMatroid X) {A B : Set X}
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
      ((M.finite_diff hA hB).toFinset).card = n →
        ((M.finiteBasis hA).toFinset).card ≤ ((M.finiteBasis hB).toFinset).card := by
  induction n with
  | zero =>
      intro A B hA hB hdiff
      apply Finset.card_le_card
      intro x hx
      have hempty : (M.finite_diff hA hB).toFinset = ∅ := Finset.card_eq_zero.mp hdiff
      simp only [Set.Finite.mem_toFinset, Finset.eq_empty_iff_forall_notMem] at hx hempty ⊢
      by_contra hxB
      exact hempty x ⟨hx, hxB⟩

  | succ k ih =>
      intro A B hA hB hdiff
      let diffAB := (M.finite_diff hA hB).toFinset

      -- 1. Pick x ∈ A \ B and swap it with some y ∈ B \ A to form a new basis A'
      obtain ⟨x, hx_fin⟩ := Finset.card_pos.mp (by dsimp [diffAB]; omega : 0 < diffAB.card)
      have hx : x ∈ A \ B := (M.finite_diff hA hB).mem_toFinset.mp hx_fin
      obtain ⟨y, hy, hA'⟩ := M.basisExchange hA hB x hx

      -- 2. Swapping preserves basis size: |A| = |A'|
      have hcard_eq : (M.finiteBasis hA').toFinset.card = (M.finiteBasis hA).toFinset.card :=
        card_swap_eq (M.finiteBasis hA) hx.1 hy.2 (M.finiteBasis hA')

      -- 3. Swapping reduces the difference with B by 1: |A' \ B| = k
      have hdiff_card : (M.finite_diff hA' hB).toFinset.card = k := by
        rw [card_diff_swap_eq hy.1 (M.finite_diff hA hB) (M.finite_diff hA' hB),
            Finset.card_erase_of_mem hx_fin, hdiff, Nat.add_sub_cancel]

      -- 4. Apply the induction hypothesis to A' and B
      calc (M.finiteBasis hA).toFinset.card
        _ = (M.finiteBasis hA').toFinset.card := hcard_eq.symm
        _ ≤ (M.finiteBasis hB).toFinset.card  := ih _ B hA' hB hdiff_card

-- ============================================================================
-- Tutorial: uniform matroids with only the basis interface
-- ============================================================================
--
-- This file keeps just the data needed for the equicardinality argument: a
-- basis predicate, finiteness of bases, and exchange. We illustrate them with
-- the uniform matroid `U(k, n)` on `Fin n`, whose bases are exactly the sets of
-- cardinality `k`. Because `Fin n` is finite, `Set.ncard = k` already implies
-- finiteness, so the `finiteBasis` field is automatic here.
--
-- The two lemmas below isolate the two facts used in every exchange step:
-- (1) equal cardinalities plus `x ∈ A \ B` force `B \ A` to be nonempty, and
-- (2) swapping preserves cardinality. Lemma (2) is a direct application of
-- `card_swap_eq` proved above.

/-- If `A` and `B` have equal finite cardinality and `x ∈ A \ B`, then some
    element of `B` lies outside `A`. Otherwise `B ⊂ A` would make the `ncard`
    inequality strict, contradicting equality. -/
lemma minimal_diff_nonempty_of_ncard_eq {A B : Set X} (hA : A.Finite)
    (hcard : A.ncard = B.ncard) {x : X} (hx : x ∈ A \ B) :
    (B \ A).Nonempty := by
  by_contra hempty
  have hsub : B ⊆ A := by
    intro z hzB
    by_cases hzA : z ∈ A
    · exact hzA
    · exact False.elim (hempty ⟨z, ⟨hzB, hzA⟩⟩)
  have hssub : B ⊂ A := by
    refine ⟨hsub, ?_⟩
    intro hAsB
    exact hx.2 (hAsB hx.1)
  have hlt := Set.ncard_lt_ncard hssub hA
  omega

/-- Swapping a point of a finite set for a fresh point preserves `ncard`;
    derived from the finset-level lemma `card_swap_eq`. -/
lemma minimal_ncard_swap {S : Set X} (hS : S.Finite) {x y : X}
    (hx : x ∈ S) (hy : y ∉ S) :
    ((S \ {x}) ∪ {y}).ncard = S.ncard := by
  have hS' : ((S \ {x}) ∪ {y}).Finite :=
    (hS.subset (by intro z hz; exact hz.1)).union (Set.finite_singleton y)
  have hcard := card_swap_eq hS hx hy hS'
  rw [Set.ncard_eq_toFinset_card _ hS', Set.ncard_eq_toFinset_card _ hS, hcard]

/-- `U(k, n)`, the rank-`k` uniform matroid on `Fin n`, in the minimal
    interface. Its exchange proof combines the two lemmas above. -/
def minimalUniformMatroid (n k : ℕ) : FiniteMatroid (Fin n) where
  isBasis A := A.ncard = k
  finiteBasis := by
    intro A hA
    exact Set.toFinite A
  basisExchange := by
    intro A B hA hB x hx
    have hfinA : A.Finite := Set.toFinite A
    have hcard : A.ncard = B.ncard := hA.trans hB.symm
    obtain ⟨y, hy⟩ := minimal_diff_nonempty_of_ncard_eq hfinA hcard hx
    refine ⟨y, hy, ?_⟩
    rw [minimal_ncard_swap hfinA hx.1 hy.2, hA]

-- Worked application of `basis_card_le_aux`: with two bases of `U(k, n)` the
-- comparison lemma gives one inequality; applying it in the other direction
-- and converting `toFinset.card` back to `ncard` gives equality.
/-- Comparing two bases of `U(k, n)` with the inductive auxiliary lemma. -/
theorem minimalUniform_card_le (n k : ℕ) {A B : Set (Fin n)}
    (hA : (minimalUniformMatroid n k).isBasis A)
    (hB : (minimalUniformMatroid n k).isBasis B) :
    ((minimalUniformMatroid n k).finiteBasis hA).toFinset.card ≤
      ((minimalUniformMatroid n k).finiteBasis hB).toFinset.card := by
  exact basis_card_le_aux (minimalUniformMatroid n k)
    (((minimalUniformMatroid n k).finite_diff hA hB).toFinset).card
    A B hA hB rfl

/-- Equicardinality recovered from the minimal interface alone. -/
theorem minimalUniform_basis_ncard_eq (n k : ℕ) {A B : Set (Fin n)}
    (hA : (minimalUniformMatroid n k).isBasis A)
    (hB : (minimalUniformMatroid n k).isBasis B) : A.ncard = B.ncard := by
  have hle := minimalUniform_card_le n k hA hB
  have hge := minimalUniform_card_le n k hB hA
  have hAcard : A.ncard =
      ((minimalUniformMatroid n k).finiteBasis hA).toFinset.card :=
    Set.ncard_eq_toFinset_card A ((minimalUniformMatroid n k).finiteBasis hA)
  have hBcard : B.ncard =
      ((minimalUniformMatroid n k).finiteBasis hB).toFinset.card :=
    Set.ncard_eq_toFinset_card B ((minimalUniformMatroid n k).finiteBasis hB)
  omega

-- A concrete numerical instance of the swap lemma: replacing `1` by `3` in
-- `{0, 1, 2}` leaves the cardinality unchanged.
example : (({0, 1, 2} : Set (Fin 4)) \ {1} ∪ {3}).ncard =
    ({0, 1, 2} : Set (Fin 4)).ncard := by
  have hS : ({0, 1, 2} : Set (Fin 4)).Finite := Set.toFinite _
  have hS' : (({0, 1, 2} : Set (Fin 4)) \ {1} ∪ {3}).Finite := Set.toFinite _
  exact minimal_ncard_swap hS (by simp) (by simp)

-- ---------------------------------------------------------------------------
-- Exercise: in `U(k, n)` there are no bases when `k > n`. Prove this by
-- comparing `A` with `Set.univ` via `Set.ncard_le_ncard`. (Work it out before
-- reading the solution below.)
--
-- Worked solution:
theorem minimalUniform_no_bases_of_large_rank (n k : ℕ) (hkn : n < k)
    {A : Set (Fin n)} (hA : (minimalUniformMatroid n k).isBasis A) : False := by
  have hle : A.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ A) Set.finite_univ
  simp only [Set.ncard_univ, Nat.card_fin] at hle
  change A.ncard = k at hA
  omega

end FiniteMatroids.Minimal
