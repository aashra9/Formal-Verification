# Chip Formal Verification

Formal verification of small digital designs and the theory behind it, at three
complementary levels:

| Level | Artifact | Tool | Question |
|---|---|---|---|
| Solver | SMT-LIB formula | Z3 | Is this formula satisfiable? |
| Program | Dafny methods and lemmas | Dafny | Do these contracts hold? |
| RTL | SystemVerilog + properties | Yosys / SymbiYosys | Are all traces safe? |

The repository is intentionally focused on *formal property/protocol proofs and
their logical foundations*.  It is **not** a simulation/UVM repository, and it
does **not** use an interactive theorem prover (Lean/Coq).  Dafny and Z3 are
included because they explain the two layers underneath the RTL flow: contract
verification and SMT solving.

It has three linked parts:

- `Lecture-Notes/` — theory-heavy notes (transition systems, BMC, k-induction,
  invariants, assumptions/vacuity, Dafny contracts, Z3/SMT).
- `code/` — runnable SystemVerilog + Sby, Dafny, and Z3 examples referenced by
  the notes.
- `labs/` — Tau notebooks with executable lab cells for each chapter.
- `docs/` — conventions, toolchain versions, and per-example evidence.

## Repository layout

```text
code/             Runnable examples
  <rtl example>/    rtl/ (DUT) + formal/ (harness + .sby)
  dafny/            Dafny contracts, loops, data, refinement, trace models
  z3/               SMT-LIB and Python examples (+ expected results)
labs/tau/         Tau lab notebooks (checked headlessly)
Lecture-Notes/    LaTeX notes (single source: Lecture-Notes.tex)
docs/             Verification plan, conventions, toolchain
scripts/          Small helpers for running proofs
docker/           Optional container wrapper around OSS CAD Suite
```

Each RTL example keeps SystemVerilog and Yosys roles separate:

```text
code/<example>/
  rtl/      Synthesizable SystemVerilog DUT (no proof assumptions)
  formal/   *_props.sv harness (assert/assume/cover) + *.sby (Yosys/Sby tasks)
```

Dafny and Z3 examples are grouped by toolchain instead of using `rtl/`+`formal/`;
see `code/dafny/README.md` and `code/z3/README.md`.

## Prerequisites

Recommended for the RTL flow: [OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build)
(Yosys, SymbiYosys, solvers).

- Docker (recommended for RTL), or a local install with `sby` on `PATH`
- Dafny 4.11+ (`dafny` on `PATH`; requires .NET)
- Z3 5.5+ (`z3` on `PATH`) and the Python bindings (`z3-solver`)
- For labs: `iverilog`/`vvp` (Icarus Verilog)
- For notes: `latexmk` + a TeX distribution

Exact local versions and install commands: `docs/toolchain.md`.

## Running proofs and examples

```bash
make list
make formal
make check-demos     # asserts the demo tasks fail/pass as documented
make pins            # checks the toolchain image pin is consistent

make formal EXAMPLE=06_req_ack_arbiter TASK=prove
make formal EXAMPLE=01_counter_invariant TASK=bmc_buggy   # expected to fail

make dafny           # verify the Dafny examples
make check-dafny     # assert the expected verification failures
make audit-dafny     # assume/{:axiom} audit demo
make z3              # run SMT-LIB and Python Z3 examples
make check-z3        # assert SMT-LIB expected results
make labs            # run and check the Tau lab notebooks
make versions        # print local tool versions
make test            # formal + demos + Dafny + Z3
```

By default the Makefile uses a local `sby` if present; otherwise it runs the RTL
proofs via the pinned OSS CAD Suite Docker image (see `Makefile`).

## Examples

### RTL (SystemVerilog + Sby)

| Example | Concept | Tasks |
|---|---|---|
| `00_intro_assert` | assert/assume/cover smoke test | `bmc prove cover` |
| `01_counter_invariant` | invariant + BMC counterexample | `bmc_buggy prove_fixed cover_fixed` |
| `02_induction_strengthening` | induction/strengthening demo | `bmc_buggy prove_good cover_good prove_weak_expected_fail prove_strengthened cover_pair` |
| `03_vacuity_demo` | vacuous assumptions / cover sanity | `prove_vacuous_demo cover_blocked_demo` |
| `04_skid_buffer` | ready/valid skid buffer protocol | `bmc cover` |
| `05_ready_valid_fifo` | FIFO invariants + shadow model | `bmc prove cover` |
| `06_req_ack_arbiter` | fixed-priority req/gnt/ack arbiter | `bmc prove cover` |

### Program and solver levels

| Directory | Concept | Commands |
|---|---|---|
| `code/dafny/` | contracts, invariants, termination, refinement, trace induction | `make dafny check-dafny` |
| `code/z3/` | SMT-LIB, models, unsat cores, bit-vectors, arrays, BMC unrolling | `make z3 check-z3` |

### Labs (Tau notebooks)

| Directory | Concept | Command |
|---|---|---|
| `labs/tau/` | executable Z3, Dafny, Verilog, and Python cells per chapter | `make labs` |

The notebooks open in the Tau mathematics workspace (`tau/`, a local reference
checkout) and are checked headlessly by `scripts/run_tau_labs.py`.  See
`labs/README.md`.

See `code/README.md`, `docs/verification-plan.md`, and
`docs/program-and-solver-plan.md`.

## Lecture notes

Theory-heavy notes (LaTeX, single file):

```bash
make notes
```

Build output: `Lecture-Notes/build/Lecture-Notes.pdf`.

The notes have three parts: Foundations, Specification and solver foundations
(Z3 and Dafny), and Practice/case studies, plus a Labs appendix that maps the
notebooks to chapters.

## Conventions

- DUTs in `rtl/` contain no proof assumptions.
- Assumptions/assertions/covers live in `formal/*_props.sv`.
- Sby modes/depths/engines live in `*.sby`.
- Dafny failure examples live under `code/dafny/06_failures/` and must fail.
- Z3 `.smt2` examples pair with a `.expected` result file.
- A claim is considered proven only when the relevant task passes and
  assumptions/covers are documented.

Details: `docs/conventions.md`.

## License

Copyright (c) 2026 Ahmed Ashraf. All rights reserved. See `LICENSE`.
