# Formal verification conventions

## Scope

This repository uses **SystemVerilog** for RTL and formal properties,
**Yosys + SymbiYosys (sby)** for RTL proof orchestration, **Dafny** for
deductive program verification, and **Z3/SMT-LIB** for solver-level examples.

The separation is deliberate:

- `code/<example>/rtl/` contains synthesizable DUTs. DUTs must not contain proof-only assumptions or verification harness logic.
- `code/<example>/formal/` contains the formal harness (`*_props.sv`) and the Sby configuration (`*.sby`).
- `.sby` files are the tool entry point: they select source files, top module, tasks, engines, and depths.
- The default Sby scripts use Yosys' built-in frontend (`read_verilog -sv -formal`) to keep SystemVerilog source separate from tool orchestration. If a block needs broader SystemVerilog support, switch that block's `.sby` `[script]` to `read_slang` (yosys-slang, available in OSS CAD Suite).

Non-RTL examples are grouped by toolchain:

- `code/dafny/` contains Dafny methods, lemmas, classes, and trace models.
- `code/z3/` contains SMT-LIB files and Python scripts using the Z3 API.
- Dafny expected failures live under `code/dafny/06_failures/` and must fail verification.
- Every SMT-LIB file has a sibling `.expected` file containing `sat` or `unsat`.
- `docs/program-and-solver-plan.md` records the expected outcome and status of every non-RTL example.

## Property classes

- `assert` (`a_*`): safety/protocol obligations that must hold.
- `assume` (`as_*`): environment/input constraints. Use only for the interface contract being verified.
- `cover` (`c_*`): witness traces. Covers are required to guard against vacuous proofs.

## Task model

Each block provides the Sby tasks that make sense for it:

- `bmc`: bounded check (fast bug finding).
- `prove`: inductive proof of safety properties (only when the properties are inductive or PDR can close them).
- `cover`: witness traces for key protocol scenarios.

Task names may be suffixed (`bmc_buggy`, `prove_fixed`, `cover_good`, `prove_vacuous_demo`, ...).
`make formal` skips `*buggy*`, `*demo*` and `*expected_fail*` tasks unless `TASK=` is given.

Typical configuration:

- `bmc`: `mode bmc`, `depth 16-20`, `smtbmc z3`
- `prove`: `mode prove`, `smtbmc z3` (mini examples) or `abc pdr` (case studies)
- `cover`: `mode cover`, `depth 16-20`, `smtbmc z3`

Harnesses should be written so they also work with the OSS CAD Suite toolchain (e.g. `smtbmc boolector`).

## Clock/reset

- Use a single explicit clock unless a block is genuinely multi-clock.
- Reset polarity/behavior must be stated in the harness and documented in `docs/verification-plan.md`.
- Canonical reset idiom (used by every harness): treat `rst_n` as an input, reset for one cycle at trace start, then release it.

```systemverilog
initial past_valid = 1'b0;
always @(posedge clk) past_valid <= 1'b1;

// Assume one reset cycle at trace start, then released.
always @(posedge clk) begin
    if (!past_valid) assume (!rst_n);
    else assume (rst_n);
end
```

- Properties are typically checked under `disable iff (!rst_n)` (or the immediate-assertion equivalent `if (past_valid && $past(rst_n))`).

## Harness structure

- The formal top is a wrapper module named `<block>_props`.
- The wrapper instantiates the DUT, defines default clocking/assumptions, and contains assertions/covers.
- Keep environment constraints minimal and explicit; document every non-trivial assumption.

## What counts as "proven"

A claim is considered proven only when:

1. the relevant Sby `prove` task passes,
2. assumptions are documented and intentionally scoped,
3. at least one meaningful `cover` task passes (non-vacuity / reachability evidence), and
4. the checked command/config is recorded (block, task, depth/engine as applicable).

Bounded `bmc` success is useful evidence but not a proof.

## Non-RTL toolchain conventions

Dafny and Z3 examples follow the same evidence discipline as the RTL examples,
with different artifacts.

### Dafny

- A file outside `06_failures/` must verify with `dafny verify`.
- A file under `06_failures/` must fail; `make check-dafny` enforces this.
- `assume` and `{:axiom}` are trust boundaries.  Run `dafny audit` and record
  any findings in the plan.
- Use `decreases` on every loop and recursive definition that Dafny cannot
  infer structurally.
- Keep examples syntax-compatible with Dafny 4 (`dafny verify file.dfy`).

### Z3 / SMT-LIB

- Each `.smt2` file must have a sibling `.expected` file with one of `sat`,
  `unsat`, or `unknown`.
- The expected result is part of the test, not a comment.
- Do not call `get-model` or `get-value` after `unsat`.
- Pin the Python bindings in `code/z3/requirements.txt`; CI installs that file.
- Prefer the weakest logic that covers the operators used.

### Versions

`docs/toolchain.md` records the versions.  `make versions` prints the local
versions, and `make pins` checks the RTL image tag.  A change to a pinned
Dafny or Z3 version is a change to the evidence and should be recorded in the
plan.
