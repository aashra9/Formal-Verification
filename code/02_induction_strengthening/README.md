# 02 Induction strengthening

Two small demos with the same lesson: a property can be true on every
reachable state yet fail 1-induction.

## Handshake FSM (`handshake.sby`)

Two small sequential designs with the same *safety intent* but different proof shape.

- `good`: never issues `req` and `gnt` in the same cycle by construction.
- `buggy`: can issue `req` and `gnt` together (BMC catches it).
- The `good` harness also asserts the support invariant `busy == (req || gnt)`.

Run:

`make formal EXAMPLE=02_induction_strengthening TASK=prove_good`

`make formal EXAMPLE=02_induction_strengthening TASK=bmc_buggy` (expected fail)

## Toggle pair (`strengthen.sby`)

`toggle_pair` keeps `a == b` on all reachable states (both bits toggle together).
The property `a_weak: !a || b` is therefore true, but it is not 1-inductive: the
unreachable state `(a,b) = (0,1)` satisfies it and toggles into `(1,0)`, which
violates it.

- `prove_weak_expected_fail`: induction fails (`UNKNOWN`).
- `prove_strengthened`: adds the helper invariant `a == b`. smtbmc assumes every
  assertion in the induction hypothesis, so the strengthened set is inductive
  and the proof passes.
- `cover_pair`: witnesses the reachable state `(1,1)`.

Run:

`make formal EXAMPLE=02_induction_strengthening TASK=prove_weak_expected_fail`

`make formal EXAMPLE=02_induction_strengthening TASK=prove_strengthened`

`make formal EXAMPLE=02_induction_strengthening TASK=cover_pair`
