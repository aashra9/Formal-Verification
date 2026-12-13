// Expected failure: the postcondition is stronger than the implementation.
// Run: dafny verify code/dafny/06_failures/max_bug.dfy

method BadMax(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
{
  m := a; // forgets b
}
