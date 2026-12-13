# Formal verification notes

These notes explain the proof style used in this repository (SystemVerilog + Yosys/SymbiYosys, Dafny, and Z3).

## Three levels

| Level | Artifact | Tool | Question |
|---|---|---|---|
| Solver | SMT-LIB formula | Z3 | Is this formula satisfiable? |
| Program | Dafny methods and lemmas | Dafny | Do these contracts hold? |
| RTL | SystemVerilog + properties | Yosys/Sby | Are all traces safe? |

The RTL flow is the main subject.  Dafny and Z3 explain the layers underneath
it: contract verification and SMT solving.  See `docs/program-and-solver-plan.md`
for the non-RTL evidence and `Lecture-Notes/` for the theory.

## Mental model

A formal proof here checks a *model*:

- **DUT** (`rtl/`): the design implementation.
- **Environment assumptions** (`formal/*_props.sv`, `assume`): constraints on inputs/protocol behavior. Assumptions define the contract under which properties are claimed.
- **Properties** (`assert`): safety/protocol obligations that must hold for all reachable states allowed by the assumptions.
- **Covers** (`cover`): witness scenarios that must be reachable. Covers protect against vacuous success (e.g. assumptions that block all interesting behavior).

If a property fails, SymbiYosys produces a counterexample trace. If it passes in `prove` mode (induction/k-induction), it is a proof for the modeled design and stated assumptions — not a proof under arbitrary illegal environments.

## SymbiYosys tasks

Each block uses three task modes:

| Task | Sby mode | Purpose | What a pass means |
|---|---|---|---|
| `bmc` | bounded model checking | find bugs quickly | no failure found within depth bound |
| `prove` | inductive proof (`smtbmc` induction or `abc pdr`) | prove safety | property holds for all reachable states (given assumptions/model) |
| `cover` | cover tracing | find witness traces | scenario is reachable |

Typical defaults in this repo:

```ini
bmc:   mode bmc   depth 16-20
prove: mode prove
cover: mode cover depth 16-20
```

Tune depth per block. Increase `prove` depth when induction needs a stronger invariant window (k-induction).

## Induction and strengthening

`prove` checks 1-induction by default.  A property can hold on every reachable
state yet fail the induction step, because an unreachable state satisfies the
property and transitions to a state that violates it.

Example `02_induction_strengthening` (`formal/strengthen.sby`) shows this:

- `toggle_pair` keeps `a == b` on all reachable states.
- `a_weak: !a || b` is true, but `(a,b) = (0,1)` satisfies it and toggles into `(1,0)`.
- `prove_weak_expected_fail` fails the induction step.
- Adding the helper invariant `a_support: a == b` as an assertion makes the
  induction hypothesis strong enough, and `prove_strengthened` passes
  (smtbmc assumes every assertion in the induction step).

## Ready/valid protocol patterns

Common properties for ready/valid interfaces:

- **Stability under backpressure (input):** if `valid && !ready`, then `valid` and `data` remain stable until accepted.
- **Stability under backpressure (output):** if `out_valid && !out_ready`, output payload/control must remain stable.
- **No data loss:** accepted input data must eventually appear at output in order (often shown with a scoreboard/reference model).
- **No duplication / no spurious output:** output transfers occur only when data is available.
- **No overflow/underflow:** FIFO/count/pointer invariants remain within bounds.

Example stability assertion:

```systemverilog
a_out_stable_when_stalled: assert property (@(posedge clk) disable iff (!rst_n)
    (out_valid && !out_ready) |=> (out_valid && $stable(out_data))
);
```

This concurrent-SVA form is illustrative. The harnesses in `code/` use immediate
assertions inside a clocked block (`if (...) assert (...)`), because the default
Yosys `read_verilog -sv -formal` frontend does not support full concurrent SVA;
switch a block's `.sby` script to `read_slang` if you want to use `assert property`.

## FIFO proof pattern

For `ready_valid_fifo`, the harness uses a small reference model (shadow memory + pointers/count):

1. Push accepted input into `ref_mem` on `in_valid && in_ready`.
2. Pop on `out_valid && out_ready`.
3. Assert DUT `count`/flags match `ref_count`.
4. Assert that when non-empty, `out_data == ref_mem[ref_rd]`.

This checks ordering and data integrity without requiring a full symbolic data-independence argument.

## Arbiter proof pattern

For request/grant/ack arbiters, check:

- **Mutual exclusion:** at most one grant.
- **Grant implies request:** no phantom grant.
- **Stability:** grant held until completion/ack.
- **Liveness-ish witness (cover):** every requester can be granted under the contract.
- **Fairness/priority rule:** encode the intended policy explicitly (fixed priority here).

Also constrain the environment to the intended handshake contract (e.g. no `ack` without grant; request held until ack if that is required).

## Writing good assumptions

Assumptions are necessary but dangerous:

- Keep them minimal and local to the interface contract.
- Never assume away the DUT's own outputs.
- Prefer protocol assumptions over one-off testbench sequences.
- Document every non-obvious assumption in `docs/verification-plan.md`.
- Add covers that would fail if assumptions over-constrain the design.

## Debugging failures

When Sby fails:

1. Inspect `formal/<block>/<block>_<task>/logfile.txt`.
2. Open the generated trace (`*.vcd` / `*.fst`) in GTKWave.
3. Identify whether the failure is:
   - a real DUT bug,
   - a missing/incorrect assertion,
   - or a wrong/missing assumption.
4. For induction failures (`prove`), check whether the property is non-inductive; add a supporting invariant or increase depth.

Useful commands:

```bash
make formal EXAMPLE=04_skid_buffer TASK=bmc
make formal EXAMPLE=06_req_ack_arbiter TASK=prove
```

## Adding a new block

1. Add DUT: `code/<example>/rtl/<name>.sv`.
2. Add harness: `code/<example>/formal/<name>_props.sv` with reset, assumptions, asserts, covers.
3. Add config: `code/<example>/formal/<name>.sby` (tasks/options/engines/script/files).
4. Add block to `docs/verification-plan.md`.
5. Run `make formal EXAMPLE=<name>` and record status.

## Limits

- Bounded checks are not proofs.
- Proofs are only as good as the model, assumptions, and property set.
- This repo uses Yosys' built-in `read_verilog -sv -formal` frontend by default. Some advanced SystemVerilog/SystemVerilog Assertions features may require switching a block to `read_slang` in its `.sby` script.
