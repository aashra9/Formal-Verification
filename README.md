# Chip Formal Verification

Formal verification of small digital-design protocols and properties using **SystemVerilog** and **Yosys/SymbiYosys (sby)**.

This repository is intentionally focused on *formal property/protocol proofs* (not simulation/UVM and not Lean). It has two linked parts:

- `Lecture-Notes/` — theory-heavy notes (transition systems, BMC, k-induction, invariants, assumptions/vacuity).
- `code/` — runnable SystemVerilog + Sby examples referenced by the notes.

## Repository layout

```text
code/             Runnable examples (each has rtl/, formal/, README.md)
Lecture-Notes/    LaTeX notes (theory + case studies)
docs/             Verification plan and conventions
scripts/          Small helpers for running proofs
docker/           Optional container wrapper around OSS CAD Suite
```

Each example keeps SystemVerilog and Yosys roles separate:

```text
code/<example>/
  rtl/      Synthesizable SystemVerilog DUT (no proof assumptions)
  formal/   *_props.sv harness (assert/assume/cover) + *.sby (Yosys/Sby tasks)
```

## Prerequisites

Recommended: [OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build) (Yosys, SymbiYosys, solvers).

- Docker (recommended), or a local install with `sby` on `PATH`
- For notes: `latexmk` + a TeX distribution

## Running proofs

```bash
make list
make formal
make check-demos     # asserts the demo tasks fail/pass as documented
make pins            # checks the toolchain image pin is consistent
make formal EXAMPLE=06_req_ack_arbiter TASK=prove
make formal EXAMPLE=01_counter_invariant TASK=bmc_buggy   # expected to fail
./scripts/run_sby.sh 05_ready_valid_fifo cover
```

By default the Makefile uses a local `sby` if present; otherwise it runs via the pinned OSS CAD Suite Docker image (see `Makefile`).

## Examples

| Example | Concept | Tasks |
|---|---|---|
| `00_intro_assert` | assert/assume/cover smoke test | `bmc prove cover` |
| `01_counter_invariant` | invariant + BMC counterexample | `bmc_buggy prove_fixed cover_fixed` |
| `02_induction_strengthening` | induction/strengthening demo | `bmc_buggy prove_good cover_good prove_weak_expected_fail prove_strengthened cover_pair` |
| `03_vacuity_demo` | vacuous assumptions / cover sanity | `prove_vacuous_demo cover_blocked_demo` |
| `04_skid_buffer` | ready/valid skid buffer protocol | `bmc cover` |
| `05_ready_valid_fifo` | FIFO invariants + shadow model | `bmc prove cover` |
| `06_req_ack_arbiter` | fixed-priority req/gnt/ack arbiter | `bmc prove cover` |

See `code/README.md` and `docs/verification-plan.md`.

## Lecture notes

Theory-heavy notes (LaTeX):

```bash
make notes
```

Build output: `Lecture-Notes/build/Lecture-Notes.pdf`.

## Conventions

- DUTs in `rtl/` contain no proof assumptions.
- Assumptions/assertions/covers live in `formal/*_props.sv`.
- Sby modes/depths/engines live in `*.sby`.
- A claim is considered proven only when the relevant Sby task passes and assumptions/covers are documented.

Details: `docs/conventions.md`.

## License

Copyright (c) 2026 Ahmed Ashraf. All rights reserved. See `LICENSE`.
