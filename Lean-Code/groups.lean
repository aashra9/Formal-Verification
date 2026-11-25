import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace HomeGroup

/-!
# A miniature group-theory tutorial

A group can be packaged very economically.  The structure below stores only
three operations and three axioms:

* `mul` with associativity,
* `one` as a *left* identity,
* `inv` giving a *left* inverse.

Notice that there is deliberately **no** `mul_one` field: the right identity
law `G.mul a G.one = a` is not an axiom here.  In the first part of this file we
derive it, and then use it to obtain the rest of the familiar group laws.
Every proof refers only to the projections of `G`; no Mathlib typeclass
instance `[Group α]` is assumed.
-/

structure Group (G : Type u) where
  mul : G → G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one : G
  one_mul : ∀ a : G, mul one a = a
  inv : G → G
  mul_left_inv : ∀ a : G, mul (inv a) a = one

/-!
## 1. Cancellation on the left

The left inverse lets us multiply by `G.inv a` on the left to undo a factor
`a`.  This is the key trick used again and again below.
-/

theorem left_cancel (G : Group α) {a b c : α}
    (h : G.mul a b = G.mul a c) : b = c := by
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv a]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc (G.inv a) a b
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc (G.inv a) a c).symm
    _ = G.mul G.one c := by rw [G.mul_left_inv a]
    _ = c := G.one_mul c

/-!
## 2. The right identity law

To prove `G.mul a G.one = a`, cancel the common left factor `G.inv a`:
both sides become `G.one` after reassociating.
-/

theorem mul_one (G : Group α) (a : α) : G.mul a G.one = a := by
  apply left_cancel G (a := G.inv a)
  calc
    G.mul (G.inv a) (G.mul a G.one)
        = G.mul (G.mul (G.inv a) a) G.one :=
          (G.mul_assoc (G.inv a) a G.one).symm
    _ = G.mul G.one G.one := by rw [G.mul_left_inv a]
    _ = G.one := G.one_mul G.one
    _ = G.mul (G.inv a) a := (G.mul_left_inv a).symm

/-!
## 3. The right inverse law

Now that `G.one` is known to be a right identity, the same cancellation trick
gives `G.mul a (G.inv a) = G.one`.
-/

theorem mul_right_inv (G : Group α) (a : α) : G.mul a (G.inv a) = G.one := by
  apply left_cancel G (a := G.inv a)
  calc
    G.mul (G.inv a) (G.mul a (G.inv a))
        = G.mul (G.mul (G.inv a) a) (G.inv a) :=
          (G.mul_assoc (G.inv a) a (G.inv a)).symm
    _ = G.mul G.one (G.inv a) := by rw [G.mul_left_inv a]
    _ = G.inv a := G.one_mul (G.inv a)
    _ = G.mul (G.inv a) G.one := (mul_one G (G.inv a)).symm

/-!
## 4. Cancellation on the right

Multiply by `G.inv a` on the right; associativity moves the parentheses so
that `left_cancel` is not needed here.
-/

theorem right_cancel (G : Group α) {a b c : α}
    (h : G.mul b a = G.mul c a) : b = c := by
  calc
    b = G.mul b G.one := (mul_one G b).symm
    _ = G.mul b (G.mul a (G.inv a)) := by rw [mul_right_inv G a]
    _ = G.mul (G.mul b a) (G.inv a) := (G.mul_assoc b a (G.inv a)).symm
    _ = G.mul (G.mul c a) (G.inv a) := by rw [h]
    _ = G.mul c (G.mul a (G.inv a)) := G.mul_assoc c a (G.inv a)
    _ = G.mul c G.one := by rw [mul_right_inv G a]
    _ = c := mul_one G c

/-!
## 5. Inverses are unique

Any right inverse of `a` equals `G.inv a`, and any left inverse of `a` also
equals `G.inv a`.  Combining the two statements gives uniqueness.
-/

theorem inv_eq_of_mul_eq_one (G : Group α) {a b : α}
    (h : G.mul a b = G.one) : G.inv a = b := by
  calc
    G.inv a = G.mul (G.inv a) G.one := (mul_one G (G.inv a)).symm
    _ = G.mul (G.inv a) (G.mul a b) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) b := (G.mul_assoc (G.inv a) a b).symm
    _ = G.mul G.one b := by rw [G.mul_left_inv a]
    _ = b := G.one_mul b

theorem inv_eq_of_mul_eq_one_left (G : Group α) {a c : α}
    (h : G.mul c a = G.one) : G.inv a = c := by
  apply right_cancel G (a := a)
  calc
    G.mul (G.inv a) a = G.one := G.mul_left_inv a
    _ = G.mul c a := h.symm

theorem inv_unique (G : Group α) {a b c : α}
    (hb : G.mul a b = G.one) (hc : G.mul c a = G.one) : b = c := by
  calc
    b = G.inv a := (inv_eq_of_mul_eq_one G (a := a) (b := b) hb).symm
    _ = c := inv_eq_of_mul_eq_one_left G (a := a) (c := c) hc

theorem inv_inv (G : Group α) (a : α) : G.inv (G.inv a) = a :=
  inv_eq_of_mul_eq_one G (a := G.inv a) (b := a) (G.mul_left_inv a)

theorem mul_eq_one_iff_eq_inv (G : Group α) (a b : α) :
    G.mul a b = G.one ↔ b = G.inv a := by
  constructor
  · intro h
    exact (inv_eq_of_mul_eq_one G (a := a) (b := b) h).symm
  · intro h
    rw [h, mul_right_inv G a]

/-!
## 6. The inverse of a product

As a final general lemma, the inverse of `a * b` is `b⁻¹ * a⁻¹`.  We prove it
by exhibiting a right inverse and applying `inv_eq_of_mul_eq_one`.
-/

theorem inv_mul (G : Group α) (a b : α) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_eq_of_mul_eq_one G (a := G.mul a b)
  calc
    G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))
        = G.mul a (G.mul b (G.mul (G.inv b) (G.inv a))) :=
          G.mul_assoc a b (G.mul (G.inv b) (G.inv a))
    _ = G.mul a (G.mul (G.mul b (G.inv b)) (G.inv a)) := by
          rw [← G.mul_assoc b (G.inv b) (G.inv a)]
    _ = G.mul a (G.mul G.one (G.inv a)) := by rw [mul_right_inv G b]
    _ = G.mul a (G.inv a) := by rw [G.one_mul (G.inv a)]
    _ = G.one := mul_right_inv G a

/-!
### Exercise

Prove that the inverse operation is injective:

    theorem inv_injective (G : Group α) {a b : α}
        (h : G.inv a = G.inv b) : a = b := ...

Hint: apply `G.inv` to both sides of `h` with `congrArg`, then use `inv_inv`.
The worked solution is just below.
-/

theorem inv_injective (G : Group α) {a b : α}
    (h : G.inv a = G.inv b) : a = b := by
  calc
    a = G.inv (G.inv a) := (inv_inv G a).symm
    _ = G.inv (G.inv b) := by rw [h]
    _ = b := inv_inv G b

/-!
## 7. A concrete model: Bool with exclusive or

Exclusive or is associative, has `false` as an identity, and every element is
its own inverse.  The required group fields below are checked by case analysis.
-/

def bxor : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

def boolXorGroup : Group Bool where
  mul := bxor
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  one := false
  one_mul := by
    intro a
    cases a <;> rfl
  inv := id
  mul_left_inv := by
    intro a
    cases a <;> rfl

example : boolXorGroup.mul true false = true := by rfl
example : boolXorGroup.mul true true = boolXorGroup.one := by rfl
example : boolXorGroup.mul boolXorGroup.one true = true := by rfl
example : boolXorGroup.inv true = true := rfl

-- Nested xor is again computed by reduction.
example : boolXorGroup.mul (boolXorGroup.mul true false) true = false := by rfl

-- The derived theorems apply to the model without any extra instances.
example : boolXorGroup.mul true boolXorGroup.one = true :=
  mul_one boolXorGroup true
example : boolXorGroup.mul false (boolXorGroup.inv false) = boolXorGroup.one :=
  mul_right_inv boolXorGroup false
example : boolXorGroup.inv (boolXorGroup.inv true) = true :=
  inv_inv boolXorGroup true
example : boolXorGroup.inv (boolXorGroup.mul true false) =
    boolXorGroup.mul (boolXorGroup.inv false) (boolXorGroup.inv true) :=
  inv_mul boolXorGroup true false
example (h : boolXorGroup.inv true = boolXorGroup.inv false) : true = false :=
  inv_injective boolXorGroup h

/-!
## 8. A second model: integers under addition

Here "`mul`" is addition, "`one`" is zero, and "`inv`" is negation.  This
shows that the structure is not tied to multiplicative notation.
-/

def intAddGroup : Group ℤ where
  mul := Int.add
  mul_assoc := by
    intro a b c
    exact add_assoc a b c
  one := 0
  one_mul := by
    intro a
    exact zero_add a
  inv := Int.neg
  mul_left_inv := by
    intro a
    exact neg_add_cancel a

example : intAddGroup.mul 2 3 = 5 := by decide
example : intAddGroup.inv 7 = -7 := by rfl
example : intAddGroup.mul 4 (intAddGroup.inv 4) = intAddGroup.one := by decide
example : intAddGroup.mul 4 (intAddGroup.inv 4) = intAddGroup.one :=
  mul_right_inv intAddGroup 4
example : intAddGroup.mul (-3) intAddGroup.one = -3 :=
  mul_one intAddGroup (-3)
example : intAddGroup.inv (intAddGroup.mul 2 3) =
    intAddGroup.mul (intAddGroup.inv 3) (intAddGroup.inv 2) :=
  inv_mul intAddGroup 2 3

end HomeGroup
