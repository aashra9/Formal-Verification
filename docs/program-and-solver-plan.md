# Program and solver verification plan

This document tracks what is checked by the non-RTL examples in `code/dafny/`
and `code/z3/`.  The SystemVerilog/Sby plan remains in
`docs/verification-plan.md`.

**Toolchain:** Dafny 4.11.0; Z3 5.5.0 and `z3-solver==5.5.0.0`.  See
`docs/toolchain.md`.

Status values: `verify-pass`, `fail-expected`, `sat-expected`, `unsat-expected`,
`audit-warns`, `not-run`.

## Dafny

| Path | Intent | Expected | Status |
|---|---|---|---|
| `00_contracts/contracts.dfy` | pre/postconditions, multiple returns, `requires` | verify | `verify-pass` |
| `01_loops/loops.dfy` | loop invariant, variant, sequence search | verify | `verify-pass` |
| `02_termination/termination.dfy` | recursive function/method, lemma, `decreases` | verify | `verify-pass` |
| `03_data/data.dfy` | seq/set/map, datatype recursion, structural lemma | verify | `verify-pass` |
| `04_hardware/counter_trace.dfy` | invariant preservation over a trace | verify | `verify-pass` |
| `04_hardware/arbiter_trace.dfy` | mutual exclusion and grant legitimacy over a trace | verify | `verify-pass` |
| `05_refinement/queue.dfy` | abstract FIFO spec + class implementation | verify | `verify-pass` |
| `06_failures/max_bug.dfy` | postcondition stronger than implementation | fail | `fail-expected` |
| `06_failures/loop_bug.dfy` | invariant too weak | fail | `fail-expected` |
| `06_failures/termination_bug.dfy` | variant does not decrease | fail | `fail-expected` |
| `07_soundness/audit_assume.dfy` | `assume` / `{:axiom}` trust boundary | audit warns | `audit-warns` |

Observed with `make dafny check-dafny audit-dafny`: all non-failure files verify
with 0 errors; the three failure files return a nonzero exit; `dafny audit`
reports two findings (the `Trusted` method with an `assume` statement and the
`Admitted` lemma with an explicit `{:axiom}` attribute), plus a warning that the
bare `assume` has no `{:axiom}` annotation.

## Z3

| Path | Theory / intent | Expected | Status |
|---|---|---|---|
| `smt2/01_arith_model.smt2` | QF_LIA, model extraction | `sat` | `sat-expected` |
| `smt2/02_unsat_core.smt2` | QF_UF, named assertions, unsat core | `unsat` | `unsat-expected` |
| `smt2/03_bv_overflow.smt2` | QF_BV, unsigned wrap-around | `sat` | `sat-expected` |
| `smt2/04_array_read_over_write.smt2` | QF_AUFBV, `select`/`store` | `unsat` | `unsat-expected` |
| `smt2/05_uf_congruence.smt2` | QF_UF, congruence | `unsat` | `unsat-expected` |
| `smt2/06_quantifier_unsat.smt2` | AUFLIA, quantifier + fixed point | `unsat` | `unsat-expected` |
| `smt2/07_bmc_counter_buggy.smt2` | hand-unrolled BMC, reachable bad state | `sat` | `sat-expected` |
| `smt2/08_bmc_counter_fixed.smt2` | hand-unrolled BMC, unreachable bad state | `unsat` | `unsat-expected` |
| `smt2/09_sudoku.smt2` | 9x9 Sudoku, integer cells, clues | `sat` | `sat-expected` |
| `smt2/10_sudoku_unsat.smt2` | Sudoku with a contradictory clue | `unsat` | `unsat-expected` |
| `python/01_overflow.py` | symbolic ALU overflow | asserts pass | `verify-pass` |
| `python/02_incremental.py` | push/pop, unsat core | asserts pass | `verify-pass` |
| `python/03_bmc.py` | Python BMC engine | sat + unsat | `verify-pass` |
| `python/04_sudoku.py` | CNF encoding + DPLL | solution checked | `verify-pass` |

Observed with `make z3 check-z3`: every `.smt2` result matches its `.expected`
file; every Python script exits 0.

## Relationship to the RTL flow

- **Z3** is the SMT engine underneath `smtbmc`; the hand-unrolled BMC examples
  are the same query shape that `smtbmc` builds automatically.
- **Dafny** is the program-level analogue of the RTL invariants: contracts,
  loop invariants, and refinement correspond to assertions, strengthening
  invariants, and shadow models.
- **Sby** adds the temporal/RTL layer: clocks, reset, traces, covers, and
  automatic unrolling/induction.
