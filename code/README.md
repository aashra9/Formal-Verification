# Code examples

Practical examples referenced by `Lecture-Notes/`.  There are two families:

- **RTL examples** (`code/<name>/`) use SystemVerilog and SymbiYosys.
- **Program/solver examples** (`code/dafny/`, `code/z3/`) use Dafny and Z3.

## RTL examples

Each RTL example is self-contained:

```text
code/<example>/
  README.md
  rtl/      # synthesizable DUT (no proof assumptions)
  formal/   # *_props.sv harness + *.sby (assert/assume/cover + tasks)
```

Run from the repo root:

```bash
make list
make formal EXAMPLE=01_counter_invariant
make formal EXAMPLE=01_counter_invariant TASK=bmc_buggy   # expected to fail
```

`make formal` skips demo/expected-fail tasks (`*buggy*`, `*demo*`, `*expected_fail*`)
unless you pass `TASK=` explicitly.

### Map

| Example | Theory concept | Expected lesson |
|---|---|---|
| `00_intro_assert` | assert/assume/cover smoke test | basic Sby flow works |
| `01_counter_invariant` | transition system + invariant + BMC CEX | buggy counter fails BMC; fixed property passes |
| `02_induction_strengthening` | 1-induction / strengthening | a true property may fail 1-induction; a helper invariant closes it (`strengthen.sby`) |
| `03_vacuity_demo` | assumptions and vacuity | overconstraining assumption gives vacuous pass; cover is blocked (run demo tasks explicitly) |
| `04_skid_buffer` | ready/valid protocol safety | stability, no loss/duplication (2-entry shadow queue) |
| `05_ready_valid_fifo` | invariants + reference model | no overflow/underflow + data ordering |
| `06_req_ack_arbiter` | FSM handshake safety | mutex, no spurious grant, stability until ack, priority |

### Toolchain notes

- Harnesses use immediate assertions (`assert`, `assume`, `cover`) inside clocked
  blocks; the built-in `read_verilog -sv -formal` frontend does not support full
  concurrent SVA (`assert property (...)`).
- `bmc`/`cover` run on `smtbmc` (Z3 here); case-study `prove` tasks use `abc pdr`.
- Avoid hierarchical references to DUT internals in harnesses; they can bind to
  stale copies in this flow.

## Program and solver examples

### Dafny (`code/dafny/`)

Dafny teaches deductive verification: contracts, loop invariants, termination,
ghost state, and refinement.  It is not used as an RTL language.

```bash
make dafny
make check-dafny
make audit-dafny
dafny verify code/dafny/04_hardware/counter_trace.dfy
```

Failure examples live under `code/dafny/06_failures/`; the soundness audit demo
lives under `code/dafny/07_soundness/`.  `make dafny` skips both.

### Z3 (`code/z3/`)

Z3 examples show the formulas underneath `smtbmc`: models, unsat cores,
bit-vectors, arrays, quantified unsat, and hand-unrolled BMC.

```bash
make z3
make check-z3
z3 code/z3/smt2/07_bmc_counter_buggy.smt2
python3 code/z3/python/03_bmc.py
```

Each `.smt2` file has a sibling `.expected` file used by `make check-z3`.

See `code/dafny/README.md` and `code/z3/README.md` for the per-file maps.
