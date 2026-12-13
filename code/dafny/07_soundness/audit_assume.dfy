// Soundness audit: `assume` and `{:axiom}` are trust boundaries.
// Verify: dafny verify code/dafny/07_soundness/audit_assume.dfy
// Audit:  dafny audit  code/dafny/07_soundness/audit_assume.dfy

method Trusted(x: int) returns (y: int)
  ensures y > 0
{
  assume x > 0;
  y := x;
}

lemma {:axiom} Admitted(x: int)
  ensures x == x
{}
