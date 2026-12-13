// Termination: recursive functions, recursive methods, and decreases clauses.
// Run: dafny verify code/dafny/02_termination/termination.dfy

function Fact(n: nat): nat
  decreases n
{
  if n == 0 then 1 else n * Fact(n - 1)
}

lemma FactPositive(n: nat)
  ensures Fact(n) >= 1
  decreases n
{
  if n > 0 {
    FactPositive(n - 1);
  }
}

method SumRec(n: nat) returns (s: nat)
  decreases n
  ensures s == n * (n + 1) / 2
{
  if n == 0 {
    s := 0;
  } else {
    var t := SumRec(n - 1);
    s := t + n;
  }
}
