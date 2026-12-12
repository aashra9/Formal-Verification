# 02 Induction strengthening

Two small sequential designs with the same *safety intent* but different proof shape.

- `good`: never issues `req` and `gnt` in the same cycle by construction.
- `buggy`: can issue `req` and `gnt` together (BMC catches it).
- Lesson: some properties are true but not 1-inductive; strengthening invariants or
  k-induction is needed. The `good` harness also asserts the support invariant
  `busy == (req || gnt)`.

Run:

`make formal EXAMPLE=02_induction_strengthening` (`prove_good`, `cover_good`)

`make formal EXAMPLE=02_induction_strengthening TASK=bmc_buggy` (expected fail)
