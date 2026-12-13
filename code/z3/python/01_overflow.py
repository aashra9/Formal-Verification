"""Symbolic ALU overflow with the Z3 Python API.

Run: python3 code/z3/python/01_overflow.py
"""

from z3 import BitVecs, Solver, sat

a, b = BitVecs("a b", 8)

s = Solver()
s.add(a + b < a)  # unsigned wrap-around condition

assert s.check() == sat, "the overflow query should be satisfiable"
m = s.model()
print("overflow:", m[a], "+", m[b])
