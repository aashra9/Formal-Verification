# Labs

Hands-on `.tau` notebooks for the lecture notes, designed for the
[Tau](../../tau) mathematics workspace.  Each notebook mixes Markdown
explanations, LaTeX, and executable Z3, Dafny, Verilog, and Python cells that
mirror the examples in `code/`.

## Notebooks

| Notebook | Accompanies | What it checks |
| --- | --- | --- |
| `tau/01_transition_systems.tau` | Ch. 2, transition systems | legal-state reachability of the 3-bit counter in Z3; counter simulation in Verilog |
| `tau/02_properties_vacuity.tau` | Ch. 3, properties and vacuity | assertion-under-assumption as unsat; a blocked cover; the same cover without the bad assumption |
| `tau/03_bmc_induction.tau` | Ch. 4, BMC and induction | depth-7 unrolling; explicit BFS; a failing 1-induction step and its strengthening |
| `tau/04_z3_smt.tau` | Ch. 5, Z3 and SMT | linear arithmetic, bit-vector wrap, read-over-write, congruence, unsat cores |
| `tau/05_dafny_contracts.tau` | Ch. 6, Dafny | contracts, loop invariants, a deliberate failure, termination, refinement |
| `tau/06_case_studies.tau` | Ch. 9-11, case studies | FIFO count bounds, arbiter mutex, the arbiter FSM in simulation, a Dafny trace lemma |
| `tau/07_sudoku_sat.tau` | Ch. 5, Z3 and SMT | 4x4 SMT-LIB sat/unsat; 9x9 in z3py; CNF + DPLL |

## Opening the notebooks

1. Build or install Tau (see `tau/README.md`).
2. Open a notebook with **Open** (`⌘O`) and pick a `.tau` file.
3. Run cells one at a time with `⌘↵`, or **Run all** from the toolbar.

## Running the labs headlessly

The notebooks are checked by `scripts/run_tau_labs.py`:

```bash
make labs                 # check every notebook
make labs LAB=05          # check labs/tau/05_*.tau
```

The runner needs `z3`, `dafny`, `iverilog`/`vvp`, and `python3` on `PATH`, plus the `z3-solver` Python package for notebooks that use z3py.  It
executes each code cell exactly as the Tau app does and compares the result
with the cell's directive.

## Cell directives

The first non-empty line of every executable cell states its expected outcome:

| Cell kind | Directive | Meaning |
| --- | --- | --- |
| `z3` | `; expect: unsat` | comma-separated `sat`/`unsat`/`unknown` sequence |
| `dafny` | `// expect: pass` | `dafny verify` succeeds (`fail`: it must not) |
| `verilog` | `// expect: pass` | compiles, simulates, prints `LAB_PASS` |
| `python` | `# expect: pass` | the script exits 0 |

Use `expect: skip` to leave a cell in the notebook without checking it.

## A note on Verilog cells

Tau runs Verilog cells through Icarus Verilog (`iverilog` + `vvp`), which is
simulation, not formal verification.  The labs use Verilog cells to make
traces concrete; the actual proof content lives in the Z3 and Dafny cells.
For the formal RTL flow, use the examples under `code/` with SymbiYosys.
