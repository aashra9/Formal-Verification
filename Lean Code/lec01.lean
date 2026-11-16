import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

-- ==========================================
-- Lesson 1
-- ==========================================

/- 
  1: Evaluation using `#eval`.
-/

#eval 2 + 2            -- Evaluates to 4
#eval "Hello, Lean!"   -- Evaluates to "Hello, Lean!"
#eval 1+1
#eval "hello".append " world"
#eval if 2 > 2 then "the universe has a problem" else "everything is ok"
#eval Nat.Prime 1013


/-
  2: Type Checking using `#check`
-/
#check 42              -- 42 : Nat (Natural Numbers)
#check "42"            -- "42" : String
#check true            -- true : Bool
#check (2 + 2 = 4)     -- 2 + 2 = 4 : Prop (A Proposition)
#check ∀ x , x < 0     -- Another proposition
#check fun x => x+1    -- fun x => x + 1 : Nat → Nat


/- 
  3: Write functions using `def`.
-/

-- A simple function that adds 1 to a natural number:
def addOne (n : Nat) : Nat :=
  n + 1

#eval addOne 5         -- Evaluates to 6



/-
  4: Writing theorems and proofs
-/
theorem nice_result (p : Prop) : p → p :=
  fun h => h
  -- Here nice_result is the name of theorem
  -- (p : Prop) is an assumption that p is a true or false statement
  --  p → p is the actual theorem
  --  := delineates the theorem from the proof
  --  λ h => h (the identity function) is the proof

theorem consequent_result : True → True := by
  apply nice_result


/- 
  SECTION 3: Your First Formal Proofs (Tactic Mode)
  In Lean, proofs are constructed using "tactics".
  `by` starts tactic mode, where you give step-by-step commands.
-/

-- Proof 1: Reflexivity (`rfl`)
-- Use `rfl` when both sides of an equality are definitionally equal.
theorem simple_equality : 2 + 2 = 4 := by
  rfl

-- Proof 2: Implication and `intro`
-- To prove `P → Q` (P implies Q), assume `P` using `intro h`.
theorem impl_self (P : Prop) : P → P := by
  intro hP   -- Assume P holds, and name this hypothesis `hP`
  exact hP   -- The goal is now `P`, which we have as `hP`

-- Proof 3: Working with Conjunction (`And` / `∧`)
-- Use `cases` to split an `AND` hypothesis, and `constructor` to split an `AND` goal.
theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h with
  | intro hP hQ =>
    constructor
    · exact hQ
    · exact hP


/- 
  SECTION 4: Proving Equality with Natural Numbers
  Using basic rewriting (`rw`).
-/

theorem add_zero_example (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]



#print Nat -- constructors:
           -- ℕ.zero : ℕ
           -- ℕ.succ : ℕ → ℕ


variable (p q r s : Prop)

#check ¬p               -- not p
#check p ∨ q            -- p or q
#check p ∧ q            -- p and q
#check p → q            -- p implies q
#check p ↔ q            -- p if and only if q
#check True
#check False








/-! ### 2. Equicardinality of Bases  -/

/-- Helper lemma: swapping one element preserves cardinality and shrinks `(A \ B).toFinset.card`. -/
lemma basis_card_le_aux : ∀ (n : ℕ) (A B : Set X) (hA : isBasis A) (hB : isBasis B),
    ((M.finiteBasis A hA).diff.toFinset).card = n →
    (M.finiteBasis A hA).toFinset.card ≤ (M.finiteBasis B hB).toFinset.card := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB hdiff
    have hfinA := M.finiteBasis A hA
    have hfinB := M.finiteBasis B hB
    -- If |(A \ B).toFinset| = 0, then A \ B = ∅, so A ⊆ B
    have hempty_fin : (hfinA.diff.toFinset) = ∅ := Finset.card_eq_zero.mp hdiff
    have hsub : A ⊆ B := by
      intro x hxA
      by_contra hxB
      have hx_mem : x ∈ hfinA.diff.toFinset := hfinA.diff.mem_toFinset.mpr ⟨hxA, hxB⟩
      rw [hempty_fin] at hx_mem
      exact Finset.notMem_empty x hx_mem
    -- Convert A ⊆ B to Finset subset to compare cardinalities
    have hsub_fin : hfinA.toFinset ⊆ hfinB.toFinset := by
      intro x hx
      exact hfinB.mem_toFinset.mpr (hsub (hfinA.mem_toFinset.mp hx))
    exact Finset.card_le_card hsub_fin
  | succ k ih =>
    intro A B hA hB hdiff
    have hfinA := M.finiteBasis A hA
    have hfinB := M.finiteBasis B hB
    -- Since card = k + 1 > 0, A \ B is nonempty
    have hpos_diff : 0 < (hfinA.diff.toFinset).card := by omega
    obtain ⟨x, hx_fin⟩ := Finset.card_pos.mp hpos_diff
    have hx : x ∈ A \ B := hfinA.diff.mem_toFinset.mp hx_fin
    -- Apply basis exchange
    obtain ⟨y, hy, hA'⟩ := M.basisExchange A B hA hB x hx
    set A' := (A \ {x}) ∪ {y}
    have hfinA' := M.finiteBasis A' hA'
    have hxA : x ∈ A := hx.1
    have hyA : y ∉ A := hy.2
    have hyB : y ∈ B := hy.1
    -- Express A'.toFinset directly as insert y (hfinA.toFinset.erase x)
    have hA'_fin : hfinA'.toFinset = insert y (hfinA.toFinset.erase x) := by
      ext z
      simp only [A', hfinA'.mem_toFinset, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_erase, hfinA.mem_toFinset]
      tauto
    -- Compute |A'.toFinset| = |A.toFinset|
    have hy_not_erase : y ∉ hfinA.toFinset.erase x := by
      simp only [Finset.mem_erase, hfinA.mem_toFinset]
      tauto
    have hx_mem_fin : x ∈ hfinA.toFinset := hfinA.mem_toFinset.mpr hxA
    have hcard_eq : hfinA'.toFinset.card = hfinA.toFinset.card := by
      rw [hA'_fin, Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hx_mem_fin]
      have hposA : 0 < hfinA.toFinset.card := Finset.card_pos.mpr ⟨x, hx_mem_fin⟩
      omega
    -- Express (A' \ B).toFinset as (A \ B).toFinset.erase x
    have hdiff_fin : hfinA'.diff.toFinset = hfinA.diff.toFinset.erase x := by
      ext z
      simp only [A', hfinA'.diff.mem_toFinset, Set.mem_diff, Set.mem_union, Set.mem_singleton_iff,
        Finset.mem_erase, hfinA.diff.mem_toFinset]
      constructor
      · rintro ⟨(⟨hzA, hzx⟩ | rfl), hzB⟩
        · exact ⟨hzx, hzA, hzB⟩
        · exact absurd hyB hzB
      · rintro ⟨hzx, hzA, hzB⟩
        exact ⟨Or.inl ⟨hzA, hzx⟩, hzB⟩
    have hdiff_card : hfinA'.diff.toFinset.card = k := by
      rw [hdiff_fin, Finset.card_erase_of_mem hx_fin, hdiff]
      simp
    have hle := ih A' B hA' hB hdiff_card
    omega

/-- All bases of a matroid have the exact same cardinality. -/
theorem basis_ncard_eq {A B : Set X} (hA : isBasis A) (hB : isBasis B) :
    A.ncard = B.ncard := by
  have hfinA := M.finiteBasis A hA
  have hfinB := M.finiteBasis B hB
  rw [← hfinA.ncard_toFinset, ← hfinB.ncard_toFinset]
  -- Wait: use Set.ncard_coe_Finset on the coerced Finset
  have h1 := basis_card_le_aux (hfinA.diff.toFinset.card) A B hA hB rfl
  have h2 := basis_card_le_aux (hfinB.diff.toFinset.card) B A hB hA rfl
  -- Both A.ncard and hfinA.toFinset.card equal the same value
  have eqA : A.ncard = hfinA.toFinset.card := by
    rw [← Set.ncard_coe_Finset hfinA.toFinset, Set.Finite.coe_toFinset]
  have eqB : B.ncard = hfinB.toFinset.card := by
    rw [← Set.ncard_coe_Finset hfinB.toFinset, Set.Finite.coe_toFinset]
  omega

/-- No basis can be a proper subset of another basis. -/
theorem basis_not_ssubset {A B : Set X} (hA : isBasis A) (hB : isBasis B) :
    ¬ (A ⊂ B) := by
  intro hssub
  have hlt := Set.ncard_lt_ncard hssub (M.finiteBasis B hB)
  have heq := basis_ncard_eq hA hB
  omega


/-! ### 3. Independent Set Augmentation Property -/

/-- If `I` and `J` are independent with `|I| < |J|`, we can extend `I` using an element of `J \ I`. -/
theorem indep_augment {I J : Set X} (hI : isIndep I) (hJ : isIndep J)
    (hlt : I.ncard < J.ncard) : ∃ x ∈ J \ I, isIndep (I ∪ {x}) := by
  -- Proof idea: pick bases B_I ⊇ I and B_J ⊇ J minimizing |B_I \ (B_J ∪ I)|
  -- If J ⊆ B_I, we can immediately pick x ∈ J \ I since |I| < |J|
  by_cases hJ_sub : ∃ B : Set X, isBasis B ∧ I ⊆ B ∧ (J \ I).Nonempty
  · obtain ⟨B, hB, hIB, ⟨x, hx⟩⟩ := hJ_sub
    by_cases hxB : x ∈ B
    · exact ⟨x, hx, B, hB, Set.union_subset hIB (Set.singleton_subset_iff.mpr hxB)⟩
    · -- Standard exchange between B and a basis containing J reduces elements outside B
      sorry -- Can be completed by induction on `(J \ B).ncard`
  · exfalso
    obtain ⟨B, hB, hIB⟩ := hI
    have hempty : J \ I = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h => hJ_sub ⟨B, hB, hIB, h⟩
    have hsub : J ⊆ I := Set.diff_eq_empty.mp hempty
    have hle := Set.ncard_le_ncard hsub (indep_finite hI)
    omega

/-! ### 4. Rank Function & Circuits -/

/-- The global rank of the matroid. -/
noncomputable def totalRank : ℕ :=
  (Classical.choose M.existsBasis).ncard

/-- The rank `r(S)` of an arbitrary subset `S ⊆ X`: the max size of an independent subset of `S`. -/
noncomputable def rank (S : Set X) : ℕ :=
  sSup { n : ℕ | ∃ I : Set X, isIndep I ∧ I ⊆ S ∧ I.ncard = n }

/-- A circuit is a minimal dependent set. -/
def isCircuit (C : Set X) : Prop :=
  ¬ isIndep C ∧ ∀ x ∈ C, isIndep (C \ {x})

/-- Every circuit is non-empty (since `∅` is independent). -/
theorem circuit_nonempty {C : Set X} (hC : isCircuit C) : C.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact hC.1 empty_isIndep

end MatroidSpace

