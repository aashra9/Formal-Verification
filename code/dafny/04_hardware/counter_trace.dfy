// A hardware-flavoured induction proof: every state in a counter trace
// satisfies the invariant, if the initial state does and every step preserves it.
// Run: dafny verify code/dafny/04_hardware/counter_trace.dfy

datatype CounterState = CounterState(count: nat)

predicate Inv(s: CounterState) {
  s.count <= 6
}

predicate Step(s: CounterState, s': CounterState, en: bool, rst: bool) {
  if rst then
    s'.count == 0
  else if en && s.count < 6 then
    s'.count == s.count + 1
  else if en && s.count == 6 then
    s'.count == 0
  else
    s'.count == s.count
}

lemma StepPreservesInv(s: CounterState, s': CounterState, en: bool, rst: bool)
  requires Inv(s)
  requires Step(s, s', en, rst)
  ensures Inv(s')
{}

lemma TraceInv(trace: seq<CounterState>, en: seq<bool>, rst: seq<bool>)
  requires |trace| > 0
  requires Inv(trace[0])
  requires |en| == |trace| - 1 && |rst| == |trace| - 1
  requires forall i :: 0 <= i < |trace| - 1 ==> Step(trace[i], trace[i+1], en[i], rst[i])
  ensures forall i :: 0 <= i < |trace| ==> Inv(trace[i])
{
  for i := 1 to |trace|
    invariant 1 <= i <= |trace|
    invariant forall j :: 0 <= j < i ==> Inv(trace[j])
  {
    StepPreservesInv(trace[i-1], trace[i], en[i-1], rst[i-1]);
  }
}
