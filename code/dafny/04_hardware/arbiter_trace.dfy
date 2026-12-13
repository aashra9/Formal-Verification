// A hardware-flavoured safety proof for a fixed-priority arbiter model.
// Run: dafny verify code/dafny/04_hardware/arbiter_trace.dfy

datatype Arb = Arb(busy: bool, gnt0: bool, gnt1: bool)

predicate Inv(a: Arb) {
  !(a.gnt0 && a.gnt1) &&
  (a.gnt0 ==> a.busy) &&
  (a.gnt1 ==> a.busy)
}

predicate Step(a: Arb, a': Arb, req0: bool, req1: bool, ack: bool) {
  if a.busy then
    if ack then a' == Arb(false, false, false)
    else a' == a
  else if req0 then a' == Arb(true, true, false)
  else if req1 then a' == Arb(true, false, true)
  else a' == a
}

lemma StepPreservesInv(a: Arb, a': Arb, req0: bool, req1: bool, ack: bool)
  requires Inv(a)
  requires Step(a, a', req0, req1, ack)
  ensures Inv(a')
{}

lemma TraceInv(trace: seq<Arb>, req0: seq<bool>, req1: seq<bool>, ack: seq<bool>)
  requires |trace| > 0
  requires Inv(trace[0])
  requires |req0| == |trace| - 1 && |req1| == |trace| - 1 && |ack| == |trace| - 1
  requires forall i :: 0 <= i < |trace| - 1 ==> Step(trace[i], trace[i+1], req0[i], req1[i], ack[i])
  ensures forall i :: 0 <= i < |trace| ==> Inv(trace[i])
{
  for i := 1 to |trace|
    invariant 1 <= i <= |trace|
    invariant forall j :: 0 <= j < i ==> Inv(trace[j])
  {
    StepPreservesInv(trace[i-1], trace[i], req0[i-1], req1[i-1], ack[i-1]);
  }
}
