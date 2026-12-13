# Verification plan

This document tracks what is formally checked for each block/example.

**Toolchain:** SystemVerilog sources in `code/*/rtl/`; formal harnesses and Sby configs in `code/*/formal/`. Proofs are run with SymbiYosys (`sby`) using the built-in `read_verilog -sv -formal` frontend. `bmc`/`cover` use `smtbmc` with Z3; case-study `prove` tasks use `abc pdr` where possible.

**Local tool versions used for the evidence below (2026-12-12, macOS 27.2.1):**

- SBY v0.71, Yosys 0.71+post, Z3 5.5.0, ABC (bundled with Yosys).

CI runs the proofs inside the pinned OSS CAD Suite image (see `OSS_CAD_SUITE_TAG` in the `Makefile`); `make pins` checks that the `Makefile`, `docker/Dockerfile` and `.github/workflows/formal.yml` agree on it.

Status values: `todo`, `bmc-pass`, `prove-pass`, `cover-pass`, `fail-expected` (a demo task that is supposed to fail), `blocked`, `not-run`.

This document covers the SystemVerilog/Sby examples.  The Dafny and Z3
evidence is tracked separately in `docs/program-and-solver-plan.md`; the tool
versions for both are in `docs/toolchain.md`.

## 00_intro_assert
- **Intent:** smoke test for the harness/assert/assume/cover + Sby flow.
- **Harness:** `code/00_intro_assert/formal/load_reg_props.sv`, `load_reg.sby` (`bmc prove cover`).
- **Assumptions:** one reset cycle at trace start, then reset released.
- **Assertions:** load captures `in_data`; hold when not loading.
- **Covers:** load after a non-load cycle.
- **Status:** `bmc-pass`, `prove-pass`, `cover-pass`.

## 01_counter_invariant
- **Intent:** small BMC counterexample and invariant proof.
- **Harness:** `code/01_counter_invariant/formal/counter_props.sv`, `counter.sby` (`bmc_buggy prove_fixed cover_fixed`).
- **Assumptions:** one reset cycle at trace start.
- **Assertions:** `count <= 6`.
- **Covers:** reaches 6.
- **Observed:** `bmc_buggy` fails with a counterexample (`a_bound`, step 9); `prove_fixed` and `cover_fixed` pass.
- **Status:** `fail-expected` (`bmc_buggy`), `prove-pass`, `cover-pass`.

## 02_induction_strengthening
- **Intent:** demonstrate a buggy handshake FSM and the role of induction/strengthening.
- **Harness:** `code/02_induction_strengthening/formal/handshake_props.sv`, `handshake.sby` (`bmc_buggy prove_good cover_good`).
- **Assumptions:** one reset cycle at trace start.
- **Assertions:** no simultaneous `req`/`gnt`; `busy` definition consistency.
- **Observed:** `bmc_buggy` fails (`a_mutex_req_gnt`, step 4); `prove_good` and `cover_good` pass.
- **Status:** `fail-expected` (`bmc_buggy`), `prove-pass`, `cover-pass`.
- **Strengthening demo:** `formal/strengthen_props.sv`, `strengthen.sby` (`prove_weak_expected_fail prove_strengthened cover_pair`) on `rtl/toggle_pair.sv`. The property `a_weak: !a || b` is true on all reachable states (`a == b` is invariant) but not 1-inductive: `(a,b)=(0,1)` satisfies it and toggles into `(1,0)`. `prove_weak_expected_fail` therefore fails induction; `prove_strengthened` adds `a_support: a == b` and passes; `cover_pair` witnesses `(1,1)`.
- **Strengthen status:** `fail-expected` (`prove_weak_expected_fail`), `prove-pass` (`prove_strengthened`), `cover-pass` (`cover_pair`).

## 03_vacuity_demo
- **Intent:** show a dangerous overconstraint.
- **Harness:** `code/03_vacuity_demo/formal/bad_counter_props.sv`, `bad_counter.sby` (`prove_vacuous_demo cover_blocked_demo`).
- **Assumptions:** intentionally bad `assume(!en)` after reset (blocks all increments; do not copy to real proofs).
- **Assertions:** `count != 7` (passes vacuously).
- **Covers:** reaches 6 (blocked by the bad assumption).
- **Observed:** `prove_vacuous_demo` passes vacuously; `cover_blocked_demo` fails with unreached cover `c_reaches_6`.
- **Status:** `prove-pass` (vacuous demo), `fail-expected` (`cover_blocked_demo`).

## 04_skid_buffer
- **Intent:** ready/valid skid buffer preserves handshake protocol and data order.
- **Harness:** `code/04_skid_buffer/formal/skid_buffer_props.sv`, `skid_buffer.sby` (`bmc cover`).
- **Assumptions:** one reset cycle at trace start; input `valid`/`data` held while stalled.
- **Assertions:** 2-entry shadow queue correspondence: `in_ready` iff space or a pop this cycle, `out_valid` iff data, head data equals `out_data`; output stable while stalled.
- **Covers:** pass-through, stall-then-release, back-to-back, fill.
- **Observed:** `bmc` and `cover` pass. `prove` is intentionally not included: model correspondence is not 1-inductive (see the notes on induction strengthening). `in_ready` stays high while the skid entry drains, so a release does not insert a bubble.
- **Status:** `bmc-pass`, `cover-pass`.

## 05_ready_valid_fifo
- **Intent:** synchronous FIFO has no overflow/underflow and preserves order.
- **Harness:** `code/05_ready_valid_fifo/formal/ready_valid_fifo_props.sv`, `ready_valid_fifo.sby` (`bmc prove cover`).
- **Proof configuration:** `DEPTH=2` (the RTL default is `DEPTH=4`; the deeper configuration is much harder for the solver).
- **Assumptions:** one reset cycle at trace start; input `valid`/`data` held while stalled.
- **Assertions:** reference-queue correspondence: `in_ready` iff space, `out_valid` iff data, head data equals `out_data`; no push when full; no pop when empty.
- **Covers:** fill, drain step, simultaneous push/pop, backpressure.
- **Observed:** `bmc` (smtbmc z3, depth 16), `prove` (abc pdr) and `cover` pass.
- **Status:** `bmc-pass`, `prove-pass`, `cover-pass`.

## 06_req_ack_arbiter
- **Intent:** fixed-priority 2-client req/gnt/ack arbiter.
- **Harness:** `code/06_req_ack_arbiter/formal/req_ack_arbiter_props.sv`, `req_ack_arbiter.sby` (`bmc prove cover`).
- **Assumptions:** ack only completes an outstanding grant; a granted client holds its request until completion.
- **Assertions:** mutual exclusion; grant implies request; no spurious grant; `busy` matches grant; grant stable until ack; ack clears grant; fixed priority.
- **Covers:** single grants, contention priority, back-to-back, hold-until-ack.
- **Observed:** `bmc` (smtbmc z3), `prove` (abc pdr) and `cover` pass.
- **Status:** `bmc-pass`, `prove-pass`, `cover-pass`.

## Notes and limitations

- Hierarchical references to DUT internals from the harness (`dut.some_reg`) are avoided: with this Yosys flow they can bind to stale witness copies. Harnesses observe ports and keep their own reference models.
- `$past`/`$stable` are used on harness-level signals only.
- Proof results are for the configured parameter values (notably FIFO `DEPTH=2`), not for all parameterizations.
- No liveness/fairness properties are checked; the arbiter's fixed priority can starve client 1.

## Evidence

| Date | Example | Task | Tool/image | Depth/engine | Result | Notes |
|---|---|---|---|---|---:|---|
| 2026-12-12 | 00_intro_assert | bmc/prove/cover | sby 0.71, Yosys 0.71+post, Z3 5.5.0 | 16/8/16, smtbmc z3 | pass | local macOS |
| 2026-12-12 | 01_counter_invariant | bmc_buggy | same | 12, smtbmc z3 | fail (expected) | CEX `a_bound` step 9 |
| 2026-12-12 | 01_counter_invariant | prove_fixed/cover_fixed | same | 8/12, smtbmc z3 | pass | |
| 2026-12-12 | 02_induction_strengthening | bmc_buggy | same | 10, smtbmc z3 | fail (expected) | CEX `a_mutex_req_gnt` step 4 |
| 2026-12-12 | 02_induction_strengthening | prove_good/cover_good | same | 8/10, smtbmc z3 | pass | |
| 2026-12-12 | 02_induction_strengthening | prove_weak_expected_fail | same | 6, smtbmc z3 | fail (expected) | induction step fails on `a_weak` |
| 2026-12-12 | 02_induction_strengthening | prove_strengthened/cover_pair | same | 6/8, smtbmc z3 | pass | helper invariant `a_support` |
| 2026-12-12 | 03_vacuity_demo | prove_vacuous_demo | same | 8, smtbmc z3 | pass (vacuous) | |
| 2026-12-12 | 03_vacuity_demo | cover_blocked_demo | same | 12, smtbmc z3 | fail (expected) | unreached `c_reaches_6` |
| 2026-12-12 | 04_skid_buffer | bmc/cover | same | 20, smtbmc z3 | pass | |
| 2026-12-12 | 05_ready_valid_fifo | bmc | same | 16, smtbmc z3 | pass | DEPTH=2 |
| 2026-12-12 | 05_ready_valid_fifo | prove | same | abc pdr | pass | DEPTH=2 |
| 2026-12-12 | 05_ready_valid_fifo | cover | same | 16, smtbmc z3 | pass | DEPTH=2 |
| 2026-12-12 | 06_req_ack_arbiter | bmc | same | 16, smtbmc z3 | pass | |
| 2026-12-12 | 06_req_ack_arbiter | prove | same | abc pdr | pass | |
| 2026-12-12 | 06_req_ack_arbiter | cover | same | 16, smtbmc z3 | pass | |
