

/-Note that 
1. Mul G holds one field: mul : G → G → G (and powers the a * b notation)
2. One G holds one field: one : G (and powers the 1 notation)
3. Inv G holds one field: inv : G → G (and powers the a⁻¹ notation)
-/


structure Group (G : Type u) where
  mul : G → G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one : G
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv : G → G
  mul_left_inv : ∀ a : G, mul (inv a) a = one


