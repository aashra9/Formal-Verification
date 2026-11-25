import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

variable {α : Type*} [DecidableEq α]

namespace FiniteMatroids.Finset

theorem basis_card_eq_of_minimal
    (Basis : Finset α → Prop)
    (B : Finset α)
    (hBmin : ∀ ⦃C : Finset α⦄,
      Basis C → B.card ≤ C.card)
    (hExchange :
      ∀ ⦃A : Finset α⦄ ⦃a : α⦄,
        Basis A →
        a ∈ A \ B →
        ∃ b ∈ B \ A,
          Basis (insert b (A.erase a)))
    {A : Finset α}
    (hA : Basis A) :
    A.card = B.card := by

  -- Strong induction on |A \ B|.
  have aux :
      ∀ n (A : Finset α),
        (A \ B).card = n →
        Basis A →
        A.card = B.card := by

    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>

      intro A hAn hA

      -- Base case: |A \ B| = 0.
      by_cases hdiff_card_zero : n = 0

      · have hdiff : A \ B = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [hAn, hdiff_card_zero]

        -- A ⊆ B.
        have hsub : A ⊆ B := by
          intro x hx
          by_contra hxB
          have hx' : x ∈ A \ B :=
            Finset.mem_sdiff.mpr ⟨hx, hxB⟩
          rw [hdiff] at hx'
          exact Finset.notMem_empty x hx'

        -- Hence |A| ≤ |B|.
        have hle : A.card ≤ B.card :=
          Finset.card_le_card hsub

        -- Minimality of B gives |B| ≤ |A|.
        have hmin : B.card ≤ A.card :=
          hBmin hA

        omega

      -- Inductive step: |A \ B| > 0.
      · have hnpos : 0 < n :=
          Nat.pos_of_ne_zero hdiff_card_zero

        -- Choose a ∈ A \ B.
        have hpos : 0 < (A \ B).card := by
          rw [hAn]
          exact hnpos

        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos

        have haA : a ∈ A :=
          (Finset.mem_sdiff.mp ha).1

        have haB : a ∉ B :=
          (Finset.mem_sdiff.mp ha).2

        -- Apply the basis exchange property.
        obtain ⟨b, hb, hA'⟩ :=
          hExchange hA ha

        have hbB : b ∈ B :=
          (Finset.mem_sdiff.mp hb).1

        have hbA : b ∉ A :=
          (Finset.mem_sdiff.mp hb).2

        -- Define the swapped set A'.
        let A' := insert b (A.erase a)

        -- Note that A' \ B = (A \ B).erase a.
        have hdiff' : A' \ B = (A \ B).erase a := by
          ext x
          simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
            · exact False.elim (hxB hbB)
            · exact ⟨hxa, hxA, hxB⟩
          · rintro ⟨hxa, hxA, hxB⟩
            exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩

        -- Therefore |(A' \ B)| = n - 1 < n.
        have hcard_diff' : (A' \ B).card = n - 1 := by
          rw [hdiff', Finset.card_erase_of_mem ha, hAn]

        have hlt : (A' \ B).card < n := by
          rw [hcard_diff']
          omega

        -- Apply the induction hypothesis to A'.
        have hA'_eq : A'.card = B.card :=
          ih (A' \ B).card hlt A' rfl hA'

        -- Swapping preserves cardinality: |A'| = |A|.
        have hb_not_erase : b ∉ A.erase a := by
          simp only [Finset.mem_erase, not_and]
          exact fun _ => hbA

        have hcard_swap : A'.card = A.card := by
          dsimp [A']
          rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem haA]
          have : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
          omega

        omega

  -- Apply aux to n = (A \ B).card.
  exact aux (A \ B).card A rfl hA

-- ============================================================================
-- Tutorial: the finset version, illustrated with U(k, n)
-- ============================================================================
--
-- When bases are finsets there is no need for `Set.ncard` or `toFinset`: the
-- whole exchange induction above runs on `Finset.card`. As a concrete model,
-- take `Fin n` as ground set and declare a finset to be a basis exactly when
-- its cardinality is `k`. This is the uniform matroid `U(k, n)`.
--
-- To apply `basis_card_eq_of_minimal` we must check two hypotheses:
--   * minimality (`B.card ≤ C.card` for every basis `C`), immediate because
--     both cards equal `k`;
--   * exchange: if `a ∈ A \ B`, then `B \ A` is nonempty (otherwise `B ⊂ A`
--     would give `B.card < A.card`), and swapping in any `b ∈ B \ A` removes
--     `a` and adds a fresh `b`, so the cardinality stays `k`.
--
-- The hypothesis `hB` that `B` is a basis is still used in both proofs below;
-- the theorem itself only needs minimality and exchange.

/-- The rank-`k` uniform basis predicate on finsets of `Fin n`. -/
def finsetUniformBasis (n k : ℕ) (A : Finset (Fin n)) : Prop := A.card = k

/-- The whole ground set is a basis of `U(n, n)`. -/
theorem finsetUniformBasis_univ (n : ℕ) :
    finsetUniformBasis n n (Finset.univ : Finset (Fin n)) := by
  simp [finsetUniformBasis]

/-- Applying `basis_card_eq_of_minimal` to `U(k, n)`: all bases have card `k`. -/
theorem finsetUniformBasis_card_eq (n k : ℕ) (B : Finset (Fin n))
    (hB : finsetUniformBasis n k B) {A : Finset (Fin n)}
    (hA : finsetUniformBasis n k A) : A.card = B.card := by
  apply basis_card_eq_of_minimal (fun C : Finset (Fin n) => finsetUniformBasis n k C)
    B (hA := hA)
  · intro C hC
    dsimp [finsetUniformBasis] at hB hC
    omega
  · intro A a hA ha
    have hb_exists : (B \ A).Nonempty := by
      by_contra hempty
      have hsub : B ⊆ A := by
        intro b hbB
        by_cases hbA : b ∈ A
        · exact hbA
        · exact False.elim (hempty ⟨b, by simp [hbB, hbA]⟩)
      have hssub : B ⊂ A := by
        refine ⟨hsub, ?_⟩
        intro hAsB
        exact (Finset.mem_sdiff.mp ha).2 (hAsB (Finset.mem_sdiff.mp ha).1)
      have hlt : B.card < A.card := Finset.card_lt_card hssub
      dsimp [finsetUniformBasis] at hA hB
      omega
    obtain ⟨b, hb⟩ := hb_exists
    refine ⟨b, hb, ?_⟩
    dsimp [finsetUniformBasis] at hA ⊢
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hb_not_erase : b ∉ A.erase a := by
      simp [hbA]
    rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem haA]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
    omega

-- A numerical application: the two 2-element finsets of `Fin 4` have the same
-- cardinality by the theorem, without counting either one by hand.
example : ({0, 1} : Finset (Fin 4)).card = ({2, 3} : Finset (Fin 4)).card := by
  exact finsetUniformBasis_card_eq 4 2 ({2, 3} : Finset (Fin 4))
    (by simp [finsetUniformBasis]) (A := {0, 1}) (by simp [finsetUniformBasis])

-- The corresponding explicit exchange step: remove `0` from `{0,1}` and add
-- `2`, coming from the basis `{2,3}`.
example : ∃ b ∈ ({2, 3} : Finset (Fin 4)) \ ({0, 1} : Finset (Fin 4)),
    finsetUniformBasis 4 2 (insert b (({0, 1} : Finset (Fin 4)).erase 0)) := by
  refine ⟨2, by simp, ?_⟩
  simp [finsetUniformBasis]

-- ---------------------------------------------------------------------------
-- Exercise: show that at rank 0 the uniform basis predicate has a unique
-- basis, namely the empty finset. (Try `Finset.card_eq_zero` before reading on.)
--
-- Worked solution:
theorem finsetUniformBasis_rank_zero_unique (n : ℕ) {A : Finset (Fin n)}
    (hA : finsetUniformBasis n 0 A) : A = ∅ := by
  dsimp [finsetUniformBasis] at hA
  exact Finset.card_eq_zero.mp hA

end FiniteMatroids.Finset

