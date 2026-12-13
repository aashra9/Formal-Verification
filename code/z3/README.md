# Z3 examples

Z3 is the SMT solver underneath Dafny and `smtbmc`.  These examples move one
level below the RTL flow: they show the formulas, models, unsat cores, and
hand-unrolled BMC queries that a model checker eventually sends to a solver.

The `.smt2` files are plain SMT-LIB 2, so they run with any recent Z3.  The
Python examples use the `z3-solver` package and show incremental solving and a
tiny BMC engine.

## Layout

```text
code/z3/
  smt2/       SMT-LIB examples; each has a .expected result file
  python/     z3-solver Python API examples
  requirements.txt
```

## Run

From the repository root:

```bash
make z3          # run every SMT-LIB and Python example
make check-z3    # compare each SMT-LIB result with its .expected file
z3 code/z3/smt2/07_bmc_counter_buggy.smt2
python3 code/z3/python/03_bmc.py
```

Install the Python bindings locally with:

```bash
python3 -m pip install -r code/z3/requirements.txt
```

## Map

| Path | Theory / concept | Expected |
|---|---|---|
| `smt2/01_arith_model.smt2` | linear integer arithmetic, `get-model` | sat |
| `smt2/02_unsat_core.smt2` | uninterpreted sort, unsat core | unsat |
| `smt2/03_bv_overflow.smt2` | bit-vectors, unsigned wrap-around | sat |
| `smt2/04_array_read_over_write.smt2` | arrays, `select`/`store` | unsat |
| `smt2/05_uf_congruence.smt2` | uninterpreted functions, congruence | unsat |
| `smt2/06_quantifier_unsat.smt2` | quantifiers, fixed point | unsat |
| `smt2/07_bmc_counter_buggy.smt2` | BMC unrolling, bad state reachable | sat |
| `smt2/08_bmc_counter_fixed.smt2` | BMC unrolling, bad state unreachable | unsat |
| `smt2/09_sudoku.smt2` | 9x9 Sudoku, 81 integer cells + clues | sat |
| `smt2/10_sudoku_unsat.smt2` | Sudoku with a contradictory clue | unsat |
| `python/01_overflow.py` | symbolic ALU overflow | sat + model |
| `python/02_incremental.py` | push/pop and unsat cores | asserts pass |
| `python/03_bmc.py` | BMC engine in Python | sat then unsat |
| `python/04_sudoku.py` | Sudoku as CNF, DPLL + unit propagation | solution checked |

## Notes

- The `.expected` files are part of the test harness; `make check-z3` reads the
  first `sat`/`unsat`/`unknown` line from Z3 and compares it.
- Do not call `(get-model)` or `(get-value ...)` after `unsat`; Z3 reports an
  error and exits nonzero.  The fixed BMC example therefore only asks
  `check-sat`.
- The local toolchain used for the recorded evidence is Z3 5.5.0
  (`z3-solver==5.5.0.0`); CI pins the same version.
