# 01 Counter invariant

Small transition-system example.

- `counter_buggy` increments a 3-bit counter and (incorrectly) wraps to 0 at 7.
- Property: `count <= 6`.
- Tasks:
  - `bmc_buggy` finds a counterexample (reaches 7) - expected to fail.
  - `prove_fixed` proves the property for `counter_fixed` (wrap at 6).
  - `cover_fixed` witnesses `count == 6`.
