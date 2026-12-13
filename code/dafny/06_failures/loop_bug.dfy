// Expected failure: the loop invariant is too weak to imply the postcondition.
// Run: dafny verify code/dafny/06_failures/loop_bug.dfy

method SumBug(n: nat) returns (s: nat)
  ensures s == n * (n + 1) / 2
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
  {
    i := i + 1;
    s := s + i;
  }
}
