import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

variable {α : Type*} [DecidableEq α]

theorem basis_card_eq_of_minimal
    (Basis : Finset α → Prop)
    (B : Finset α)
    (_hB : Basis B)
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
      by_cases hn : n = 0

      · have hdiff : A \ B = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [hAn, hn]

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
          Nat.pos_of_ne_zero hn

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




