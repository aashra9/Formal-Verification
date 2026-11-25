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

theorem FiniteMatroid.finite_diff {A B : Set X} (hA : M.isBasis A) (_hB : M.isBasis B) :
    (A \ B).Finite :=
  (M.finiteBasis hA).subset fun _ hx => hx.1

/-- Helper lemma: swapping one element preserves cardinality and shrinks `(A \ B)`. -/
lemma basis_card_le_aux (n : ℕ) :
    ∀ (A B : Set X) (hA : M.isBasis A) (hB : M.isBasis B),
      ((M.finite_diff hA hB).toFinset).card = n →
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
        have hx_mem : x ∈ (M.finite_diff hA hB).toFinset := by
          rw [(M.finite_diff hA hB).mem_toFinset]
          exact ⟨hfinA.mem_toFinset.mp hx, hxB⟩
        have hempty_fin : (M.finite_diff hA hB).toFinset = ∅ := Finset.card_eq_zero.mp hdiff
        simp [hempty_fin] at hx_mem
      exact Finset.card_le_card hsub_fin
  | succ k ih =>
      intro A B hA hB hdiff
      have hfinA := M.finiteBasis hA
      have hfinB := M.finiteBasis hB
      let hdiffFin := M.finite_diff hA hB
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
      let hdiff'Fin := M.finite_diff hA' hB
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
  have hAB_le := basis_card_le_aux M ((M.finite_diff hA hB).toFinset).card A B hA hB rfl
  have hBA_le := basis_card_le_aux M ((M.finite_diff hB hA).toFinset).card B A hB hA rfl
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



-- ============================================================================
-- Tutorial: reading the axioms, then two concrete finite matroids
-- ============================================================================
--
-- The structure above packages three interlocking views of "independence" on a
-- finite ground set:
--
--   1. bases are maximal independent sets and must satisfy basis exchange;
--   2. circuits are minimal dependent sets and must satisfy elimination;
--   3. `basis_iff_maximal_indep` says a set is a basis exactly when it contains
--      no circuit and adding any new element creates a circuit.
--
-- The theorem `basis_ncard_eq` uses only the basis field `basisExchange`: the
-- circuit fields are present so that we can also *construct* matroids and check
-- all the axioms in the examples below. We start with one cardinality lemma
-- that is pure set theory, and then use it to verify exchange for a model.

/-- Deleting `x` from a finite set and inserting a fresh point `y` does not
    change `ncard`. This is the set-level version of the finset swap used inside
    `basis_card_le_aux`; comparing `toFinset`s makes the arithmetic explicit. -/
lemma tutorial_ncard_swap {S : Set X} (hS : S.Finite) {x y : X}
    (hx : x ∈ S) (hy : y ∉ S) :
    ((S \ {x}) ∪ {y}).ncard = S.ncard := by
  have hdiff : (S \ {x}).Finite := hS.subset (by intro z hz; exact hz.1)
  have hS' : ((S \ {x}) ∪ {y}).Finite :=
    hdiff.union (Set.finite_singleton y)
  have heq : hS'.toFinset = insert y (hS.toFinset.erase x) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hy_not : y ∉ hS.toFinset.erase x := by
    simp [hS.mem_toFinset, hy]
  have hx_mem : x ∈ hS.toFinset := by
    simpa [hS.mem_toFinset] using hx
  rw [Set.ncard_eq_toFinset_card _ hS', Set.ncard_eq_toFinset_card _ hS, heq,
    Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx_mem]
  have hpos : 0 < hS.toFinset.card := Finset.card_pos.mpr ⟨x, hx_mem⟩
  omega

-- Example 1: the free matroid on `Fin n`.
--
-- The only basis is the whole ground set, and there are no circuits at all.
-- Notice how each field of the structure becomes a one-line proof: exchange is
-- vacuous, and in the bridge axiom the second conjunct forces every point into
-- the candidate basis.
/-- The free matroid on `Fin n`: bases are `Set.univ`, circuits do not exist. -/
def tutorialFreeMatroid (n : ℕ) : FiniteMatroid (Fin n) where
  isBasis A := A = Set.univ
  finiteBasis := by
    intro A hA
    rw [hA]
    exact Set.finite_univ
  basisExchange := by
    intro A B hA hB x hx
    simp [hA, hB] at hx
  isCircuit _ := False
  circuitNotEmpty := by
    intro C hC
    exact False.elim hC
  circuitMinimal := by
    intro C₁ C₂ hC₁ hC₂ hsub
    exact False.elim hC₁
  circuitElim := by
    intro C₁ C₂ e hC₁ hC₂ hne he
    exact False.elim hC₁
  basis_iff_maximal_indep := by
    intro B
    constructor
    · intro hB
      rw [hB]
      simp
    · intro h
      apply Set.eq_univ_of_forall
      intro x
      by_contra hxB
      obtain ⟨C, hC, hsub⟩ := h.2 x hxB
      exact False.elim hC

-- Example 2: the rank-one matroid on `Fin 2`.
--
-- Its bases are the two singletons `{0}` and `{1}`; its only circuit is
-- `Set.univ`. Unlike the free matroid, the exchange axiom is genuinely used:
-- from `{0}` and `{1}` we swap `0` for `1`, and conversely.
/-- The rank-one uniform matroid on the two-element set `Fin 2`. -/
def tutorialRankOneFin2 : FiniteMatroid (Fin 2) where
  isBasis A := A = ({0} : Set (Fin 2)) ∨ A = ({1} : Set (Fin 2))
  finiteBasis := by
    intro A hA
    rcases hA with rfl | rfl
    · exact Set.finite_singleton 0
    · exact Set.finite_singleton 1
  basisExchange := by
    intro A B hA hB x hx
    rcases hA with rfl | rfl
    · rcases hB with rfl | rfl
      · simp at hx
      · refine ⟨1, by simp, ?_⟩
        have hx0 : x = 0 := by simpa using hx
        subst x
        simp
    · rcases hB with rfl | rfl
      · refine ⟨0, by simp, ?_⟩
        have hx1 : x = 1 := by simpa using hx
        subst x
        simp
      · simp at hx
  isCircuit C := C = Set.univ
  circuitNotEmpty := by
    intro C hC
    rw [hC]
    exact Set.univ_nonempty
  circuitMinimal := by
    intro C₁ C₂ hC₁ hC₂ hsub
    exact hC₁.trans hC₂.symm
  circuitElim := by
    intro C₁ C₂ e hC₁ hC₂ hne he
    exact False.elim (hne (hC₁.trans hC₂.symm))
  basis_iff_maximal_indep := by
    intro B
    constructor
    · intro hB
      rcases hB with rfl | rfl
      · constructor
        · intro C hC hsub
          rw [hC] at hsub
          have h1_mem_univ : (1 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := by simp
          have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hsub h1_mem_univ
          simp at this
        · intro x hxB
          refine ⟨Set.univ, rfl, ?_⟩
          intro z hz
          fin_cases x <;> fin_cases z <;> simp_all
      · constructor
        · intro C hC hsub
          rw [hC] at hsub
          have h0_mem_univ : (0 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := by simp
          have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hsub h0_mem_univ
          simp at this
        · intro x hxB
          refine ⟨Set.univ, rfl, ?_⟩
          intro z hz
          fin_cases x <;> fin_cases z <;> simp_all
    · intro h
      rcases h with ⟨hnoCircuit, hcomplete⟩
      by_cases h0_mem_B : (0 : Fin 2) ∈ B
      · by_cases h1_mem_B : (1 : Fin 2) ∈ B
        · have hBuniv : B = Set.univ := by
            apply Set.eq_univ_of_forall
            intro z
            fin_cases z <;> assumption
          exact False.elim ((hnoCircuit Set.univ rfl) (by rw [hBuniv]))
        · left
          apply Set.Subset.antisymm
          · intro z hz
            fin_cases z <;> simp_all
          · intro z hz
            simp at hz
            subst z
            exact h0_mem_B
      · right
        have hBone : B ⊆ ({1} : Set (Fin 2)) := by
          intro z hz
          fin_cases z <;> simp_all
        obtain ⟨C, hC, hCsub⟩ := hcomplete 0 h0_mem_B
        have h1_mem_insert : (1 : Fin 2) ∈ insert 0 B := by
          apply hCsub
          rw [hC]
          simp
        have h1_mem_B_of_insert : (1 : Fin 2) ∈ B := by
          simp at h1_mem_insert
          exact h1_mem_insert
        apply Set.Subset.antisymm hBone
        intro z hz
        simp at hz
        subst z
        exact h1_mem_B_of_insert

-- Applying the theorems: `basis_ncard_eq` turns the abstract equicardinality
-- theorem into a concrete computation in the free matroid.
/-- Every basis of the free matroid on `Fin n` has exactly `n` elements. -/
theorem tutorialFree_basis_ncard (n : ℕ) {A : Set (Fin n)}
    (hA : (tutorialFreeMatroid n).isBasis A) : A.ncard = n := by
  have h := basis_ncard_eq (tutorialFreeMatroid n) hA
    (show (tutorialFreeMatroid n).isBasis Set.univ from rfl)
  rw [h]
  simp

-- A second application: `basis_not_ssubset` implies that inclusion between two
-- bases is antisymmetric. This derivation works for *any* matroid satisfying
-- the interface, not just for our two models.
/-- Two bases ordered by inclusion are equal. -/
theorem tutorialBasis_eq_of_subset {A B : Set X} (hA : M.isBasis A)
    (hB : M.isBasis B) (hsub : A ⊆ B) : A = B := by
  by_contra hne
  have hnsub : ¬ B ⊆ A := by
    intro hBA
    exact hne (Set.Subset.antisymm hsub hBA)
  exact basis_not_ssubset M hA hB ⟨hsub, hnsub⟩

-- Applying `basisExchange` itself in the rank-one model: there is a basis
-- obtained by swapping `0 ∈ {0} \ {1}` for an element of `{1} \ {0}`.
/-- A concrete exchange step in `tutorialRankOneFin2`. -/
theorem tutorialRankOne_exchange :
    ∃ y ∈ ({(1 : Fin 2)} : Set (Fin 2)) \ ({0} : Set (Fin 2)),
      (tutorialRankOneFin2).isBasis ((({0} : Set (Fin 2)) \ {0}) ∪ {y}) := by
  simpa using (tutorialRankOneFin2.basisExchange
    (show (tutorialRankOneFin2).isBasis ({0} : Set (Fin 2)) from Or.inl rfl)
    (show (tutorialRankOneFin2).isBasis ({1} : Set (Fin 2)) from Or.inr rfl)
    (0 : Fin 2) (by simp))

-- ---------------------------------------------------------------------------
-- Exercise: without unfolding `isBasis`, prove that every basis `A` of the
-- rank-one matroid has cardinality one, by comparing `A` with the basis `{0}`
-- using `basis_ncard_eq`. (Try it before reading the solution below.)
--
-- Worked solution:
theorem tutorialRankOne_ncard (A : Set (Fin 2))
    (hA : (tutorialRankOneFin2).isBasis A) : A.ncard = 1 := by
  have h := basis_ncard_eq tutorialRankOneFin2 hA
    (show (tutorialRankOneFin2).isBasis ({0} : Set (Fin 2)) from Or.inl rfl)
  rw [h]
  simp

end FiniteMatroids
