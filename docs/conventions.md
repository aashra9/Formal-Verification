# Formal verification conventions

## Scope

This repository uses **SystemVerilog** for RTL and formal properties, and **Yosys + SymbiYosys (sby)** for proof orchestration.

The separation is deliberate:

- `code/<example>/rtl/` contains synthesizable DUTs. DUTs must not contain proof-only assumptions or verification harness logic.
- `code/<example>/formal/` contains the formal harness (`*_props.sv`) and the Sby configuration (`*.sby`).
- `.sby` files are the tool entry point: they select source files, top module, tasks, engines, and depths.
- The default Sby scripts use Yosys' built-in frontend (`read_verilog -sv -formal`) to keep SystemVerilog source separate from tool orchestration. If a block needs broader SystemVerilog support, switch that block's `.sby` `[script]` to `read_slang` (yosys-slang, available in OSS CAD Suite).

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
