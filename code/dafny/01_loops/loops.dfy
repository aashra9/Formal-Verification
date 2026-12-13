// Loops: invariants, termination, and sequence reasoning.
// Run: dafny verify code/dafny/01_loops/loops.dfy

method SumTo(n: nat) returns (s: nat)
  ensures s == n * (n + 1) / 2
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s == i * (i + 1) / 2
    decreases n - i
  {
    i := i + 1;
    s := s + i;
  }
}

method FindFirst(xs: seq<int>, key: int) returns (idx: int)
  ensures -1 <= idx < |xs|
  ensures idx >= 0 ==> xs[idx] == key
  ensures idx == -1 ==> forall i :: 0 <= i < |xs| ==> xs[i] != key
{
  idx := 0;
  while idx < |xs| && xs[idx] != key
    invariant 0 <= idx <= |xs|
    invariant forall i :: 0 <= i < idx ==> xs[i] != key
    decreases |xs| - idx
  {
    idx := idx + 1;
  }
  if idx == |xs| {
    idx := -1;
  }
}
