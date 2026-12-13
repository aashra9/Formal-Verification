# Dafny examples

Dafny is a verification-aware programming language: methods carry contracts,
loops carry invariants, and the verifier discharges the resulting proof
obligations with an SMT solver.  These examples are the program-level
counterpart to the SystemVerilog/`sby` blocks in `code/`.

Dafny is **not** used to model RTL here.  It is used to teach the same ideas
(contracts, invariants, termination, refinement, ghost state) in a setting
where the state space is unbounded and the proof is deductive.

## Layout

```text
code/dafny/
  00_contracts/    preconditions, postconditions, return values
  01_loops/        loop invariants, variants, sequence reasoning
  02_termination/  recursive functions/methods and decreases clauses
  03_data/         sequences, maps, sets, datatypes, lemmas
  04_hardware/     counter and arbiter trace-induction models
  05_refinement/   abstract FIFO spec + class implementation
  06_failures/     expected verification failures
  07_soundness/    assume / {:axiom} audit demo
```

## Run

From the repository root:

```bash
make dafny          # verify every non-failure example
make check-dafny    # assert that the failure examples fail
dafny verify code/dafny/04_hardware/counter_trace.dfy
dafny audit  code/dafny/07_soundness/audit_assume.dfy
```

`make dafny` intentionally skips `06_failures/` and `07_soundness/`:
the failure examples must fail, and the soundness demo produces warnings that
`dafny verify` treats as errors unless `--allow-warnings` is passed.

## Map

| Path | Concept | Expected |
|---|---|---|
| `00_contracts/contracts.dfy` | `requires`/`ensures`, multiple returns | verify |
| `01_loops/loops.dfy` | loop invariant, `decreases`, sequence search | verify |
| `02_termination/termination.dfy` | recursive function, lemma, recursive method | verify |
| `03_data/data.dfy` | seq/set/map, datatypes, structural lemmas | verify |
| `04_hardware/counter_trace.dfy` | trace induction for a counter invariant | verify |
| `04_hardware/arbiter_trace.dfy` | mutual exclusion / grant legitimacy by induction | verify |
| `05_refinement/queue.dfy` | abstract FIFO and class implementation | verify |
| `06_failures/max_bug.dfy` | postcondition too strong | fail (expected) |
| `06_failures/loop_bug.dfy` | invariant too weak | fail (expected) |
| `06_failures/termination_bug.dfy` | variant does not decrease | fail (expected) |
| `07_soundness/audit_assume.dfy` | `assume` / `{:axiom}` trust boundary | audit warns |

## Tool version

Tested with Dafny 4.11.0.  CI pins that version in
`.github/workflows/dafny.yml`.
