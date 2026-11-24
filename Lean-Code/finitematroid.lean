import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped Classical

namespace FiniteMatroids

variable {X : Type*}

/-- A minimal finite-matroid interface sufficient for basis equicardinality. -/
structure FiniteMatroid (X : Type*) where
    --- Basis axioms
    isBasis : Set X → Prop
    finiteBasis : ∀ {A : Set X}, isBasis A → A.Finite
    basisExchange :
        ∀ {A B : Set X}, isBasis A → isBasis B → ∀ x ∈ A \ B, ∃ y, y ∈ B \ A ∧ isBasis ((A \ {x}) ∪ {y})
    --- Circuit axioms
    isCircuit : Set X → Prop
    circuitNotEmpty : ∀ {C : Set X}, isCircuit C → C.Nonempty
    circuitMinimal : ∀ {C₁ C₂ : Set X}, isCircuit C₁ → isCircuit C₂ → C₁ ⊆ C₂ → C₁ = C₂
    circuitElim :
    ∀ {C₁ C₂ : Set X} {e : X}, isCircuit C₁ → isCircuit C₂ → C₁ ≠ C₂ → e ∈ C₁ ∩ C₂ →
      ∃ C₃, isCircuit C₃ ∧ C₃ ⊆ (C₁ ∪ C₂) \ {e}

    -- Bridge axiom: Bases are maximal subsets containing no circuit
    basis_iff_maximal_indep :
        ∀ {B : Set X}, isBasis B ↔
        (∀ C, isCircuit C → ¬ (C ⊆ B)) ∧
        (∀ x ∉ B, ∃ C, isCircuit C ∧ C ⊆ insert x B)

variable (M : FiniteMatroid X)

theorem FiniteMatroid.diffFinite {A B : Set X} (hA : M.isBasis A) (_hB : M.isBasis B) :
    (A \ B).Finite :=
  (M.finiteBasis hA).subset fun _ hx => hx.1

/-- Helper lemma: swapping one element preserves cardinality and shrinks `(A \ B)`. -/
lemma basis_card_le_aux (n : ℕ) :
    ∀ (A B : Set X) (hA : M.isBasis A) (hB : M.isBasis B),
      ((M.diffFinite hA hB).toFinset).card = n →
        ((M.finiteBasis hA).toFinset).card ≤ ((M.finiteBasis hB).toFinset).card := by
  induction n with
  | zero =>
      intro A B hA hB hdiff
      have hfinA := M.finiteBasis hA
      have hfinB := M.finiteBasis hB
      have hsub_fin : hfinA.toFinset ⊆ hfinB.toFinset := by
        intro x hx
        rw [hfinB.mem_toFinset]
        by_contra hxB
        have hx_mem : x ∈ (M.diffFinite hA hB).toFinset := by
          rw [(M.diffFinite hA hB).mem_toFinset]
          exact ⟨hfinA.mem_toFinset.mp hx, hxB⟩
        have hempty_fin : (M.diffFinite hA hB).toFinset = ∅ := Finset.card_eq_zero.mp hdiff
        simp [hempty_fin] at hx_mem
      exact Finset.card_le_card hsub_fin
  | succ k ih =>
      intro A B hA hB hdiff
      have hfinA := M.finiteBasis hA
      have hfinB := M.finiteBasis hB
      let hdiffFin := M.diffFinite hA hB
      have hpos_diff : 0 < hdiffFin.toFinset.card := by omega
      obtain ⟨x, hx_fin⟩ := Finset.card_pos.mp hpos_diff
      have hx : x ∈ A \ B := hdiffFin.mem_toFinset.mp hx_fin
      obtain ⟨y, hy, hA'⟩ := M.basisExchange hA hB x hx
      let A' := (A \ {x}) ∪ {y}
      have hfinA' := M.finiteBasis hA'
      have hxA : x ∈ A := hx.1
      have hyA : y ∉ A := hy.2
      have hyB : y ∈ B := hy.1
      have hA'_fin : hfinA'.toFinset = insert y (hfinA.toFinset.erase x) := by
        ext z
        constructor
        · intro hz
          have hz' : z ∈ A' := hfinA'.mem_toFinset.mp hz
          rcases hz' with ⟨hzA, hzx⟩ | rfl
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨by simpa using hzx, hfinA.mem_toFinset.mpr hzA⟩))
          · exact Finset.mem_insert.mpr (Or.inl rfl)
        · intro hz
          rw [hfinA'.mem_toFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Or.inr rfl
          · rcases Finset.mem_erase.mp hz with ⟨hzx, hzA⟩
            exact Or.inl ⟨hfinA.mem_toFinset.mp hzA, by simpa using hzx⟩
      have hy_not_erase : y ∉ hfinA.toFinset.erase x := by
        simp [hfinA.mem_toFinset, hyA]
      have hx_mem_fin : x ∈ hfinA.toFinset := hfinA.mem_toFinset.mpr hxA
      have hcard_eq : hfinA'.toFinset.card = hfinA.toFinset.card := by
        rw [hA'_fin, Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hx_mem_fin]
        have hposA : 0 < hfinA.toFinset.card := Finset.card_pos.mpr ⟨x, hx_mem_fin⟩
        omega
      let hdiff'Fin := M.diffFinite hA' hB
      have hdiff'_fin : hdiff'Fin.toFinset = hdiffFin.toFinset.erase x := by
        ext z
        constructor
        · intro hz
          have hz' : z ∈ A' \ B := hdiff'Fin.mem_toFinset.mp hz
          rcases hz' with ⟨hzA', hzB⟩
          rcases hzA' with ⟨hzA, hzx⟩ | rfl
          · refine Finset.mem_erase.mpr ?_
            constructor
            · simpa using hzx
            · rw [hdiffFin.mem_toFinset]
              exact ⟨hzA, hzB⟩
          · exact (hzB hyB).elim
        · intro hz
          rcases Finset.mem_erase.mp hz with ⟨hzx, hzD⟩
          have hzD' : z ∈ A \ B := hdiffFin.mem_toFinset.mp hzD
          rw [hdiff'Fin.mem_toFinset]
          exact ⟨Or.inl ⟨hzD'.1, by simpa using hzx⟩, hzD'.2⟩
      have hdiff_card : hdiff'Fin.toFinset.card = k := by
        rw [hdiff'_fin, Finset.card_erase_of_mem hx_fin, hdiff]
        simp
      have hle := ih A' B hA' hB hdiff_card
      simpa [hcard_eq] using hle

/-- All bases of a finite matroid have the same cardinality. -/
theorem basis_ncard_eq {A B : Set X} (hA : M.isBasis A) (hB : M.isBasis B) :
    A.ncard = B.ncard := by
  have hfinA := M.finiteBasis hA
  have hfinB := M.finiteBasis hB
  have h1 := basis_card_le_aux M ((M.diffFinite hA hB).toFinset).card A B hA hB rfl
  have h2 := basis_card_le_aux M ((M.diffFinite hB hA).toFinset).card B A hB hA rfl
  have eqA : A.ncard = hfinA.toFinset.card := by
    rw [← Set.ncard_coe_finset hfinA.toFinset, Set.Finite.coe_toFinset hfinA]
  have eqB : B.ncard = hfinB.toFinset.card := by
    rw [← Set.ncard_coe_finset hfinB.toFinset, Set.Finite.coe_toFinset hfinB]
  omega




/-- No basis can be a proper subset of another basis. -/
theorem basis_not_ssubset {A B : Set X} (hA : M.isBasis A) (hB : M.isBasis B) :
    ¬ (A ⊂ B) := by
  intro hssub
  have hlt := Set.ncard_lt_ncard hssub (M.finiteBasis hB)
  have heq := basis_ncard_eq M hA hB
  omega






end FiniteMatroids
