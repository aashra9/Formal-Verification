// Contracts: preconditions, postconditions, and return values.
// Run: dafny verify code/dafny/00_contracts/contracts.dfy

method Abs(x: int) returns (y: int)
  ensures y >= 0
  ensures y == x || y == -x
{
  if x >= 0 {
    y := x;
  } else {
    y := -x;
  }
}

method Max(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
  ensures m == a || m == b
{
  if a >= b {
    m := a;
  } else {
    m := b;
  }
}

method DivMod(a: nat, b: nat) returns (q: nat, r: nat)
  requires b > 0
  ensures a == q * b + r
  ensures r < b
{
  q := a / b;
  r := a % b;
}

method Swap(x: int, y: int) returns (xOut: int, yOut: int)
  ensures xOut == y && yOut == x
{
  xOut := y;
  yOut := x;
}
