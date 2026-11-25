import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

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

-- ==========================================
-- Worked examples: instance laws and polymorphism
-- ==========================================

-- `#synth` shows which instance instance search selects for a class.
#synth Add Bit
#synth Mul Bit
#synth Zero Bit
#synth One Bit

namespace Lec05Examples

-- 1. A law about a class operation is proved by inspecting the instance.  Here
--    `0 : Bit` is `⟨false⟩`, and XOR with `false` is the identity.
theorem bit_add_zero (a : Bit) : a + 0 = a := by
  rcases a with ⟨v⟩
  cases v <;> rfl

-- 2. XOR is associative.  Since `Bit` has only two values, case analysis on
--    every argument gives eight trivial goals; no induction is needed.
theorem bit_add_assoc (a b c : Bit) : (a + b) + c = a + (b + c) := by
  rcases a with ⟨va⟩
  rcases b with ⟨vb⟩
  rcases c with ⟨vc⟩
  cases va <;> cases vb <;> cases vc <;> rfl

-- 3. For `Nat`, Mathlib already supplies the `AddCommMonoid` instance, so the
--    monoid laws come from named theorems (or `simp`) instead of case splits.
theorem nat_addMonoid_laws (a b c : Nat) :
    (a + b) + c = a + (b + c) ∧ 0 + a = a ∧ a + 0 = a := by
  constructor
  · exact Nat.add_assoc a b c
  · constructor <;> simp

-- 4. A polymorphic theorem only assumes `[AddCommMonoid α]`; it works for
--    `Nat`, `ℤ`, `ℚ`, `ℝ`, ... without knowing which type `α` is.  `ac_rfl`
--    rearranges the sum using associativity and commutativity.
theorem addTwice_add {α : Type} [AddCommMonoid α] (a b : α) :
    addTwice (a + b) = addTwice a + addTwice b := by
  unfold addTwice
  ac_rfl

-- Exercise: show that XOR cancels itself, i.e. `a + a = 0` for every `Bit`.
-- This is the key law making `(Bit, XOR)` a group of exponent two.
theorem bit_add_self (a : Bit) : a + a = 0 := by
  rcases a with ⟨v⟩
  cases v <;> rfl

end Lec05Examples
