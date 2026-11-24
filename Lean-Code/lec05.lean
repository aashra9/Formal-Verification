import Mathlib

-- ==========================================
-- Lecture 5: Type Classes and Algebraic Structure
-- ==========================================

-- Type classes are Lean's mechanism for ad-hoc polymorphism.
-- A type class bundles operations (like `+`, `*`, `zero`, `one`) with a type,
-- and Lean automatically finds the right instance when you write `a + b`.
-- Mathlib provides instances for `Nat`, `ℤ`, `ℚ`, `ℝ`, and many more.

-- A two-element type: bits `0` and `1`.
structure Bit where
  val : Bool

instance : Add Bit where
  add a b := ⟨Bool.xor a.val b.val⟩

instance : Mul Bit where
  mul a b := ⟨Bool.and a.val b.val⟩

instance : Zero Bit where
  zero := ⟨false⟩

instance : One Bit where
  one := ⟨true⟩

-- A polymorphic function: works for any type that has an `Add` instance.
def addTwice {α : Type} [Add α] (a : α) : α := a + a

#eval addTwice (⟨true⟩ : Bit)

-- Commutativity of addition on bits follows from commutativity of XOR.
theorem add_comm_bit (a b : Bit) : a + b = b + a := by
  calc
    a + b = ⟨Bool.xor a.val b.val⟩ := rfl
    _ = ⟨Bool.xor b.val a.val⟩ := by rw [Bool.xor_comm]
    _ = b + a := rfl

-- `Nat`, `ℤ`, `ℚ`, and `ℝ` already have `Semiring`, `AddCommMonoid`,
-- `LinearOrder`, and many other instances in Mathlib.
#check ((2 : ℕ) + 2)
#check ((2 : ℕ) * 3)
#check (Nat.le_refl 2)

-- `decide` uses type-class resolution to prove decidable propositions.
example : (2 : ℕ) + 2 = 4 := by decide
