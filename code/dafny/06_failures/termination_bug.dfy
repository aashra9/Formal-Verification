// Expected failure: the loop variant does not decrease.
// Run: dafny verify code/dafny/06_failures/termination_bug.dfy

method Stuck(n: nat) {
  var i := 0;
  while i < n
    decreases n - i
  {
    // forgot to increment i
  }
}
