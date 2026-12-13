"""Incremental solving and unsat cores with the Z3 Python API.

Run: python3 code/z3/python/02_incremental.py
"""

from z3 import And, Bools, Implies, Not, Or, Solver, unsat

p, q = Bools("p q")

s = Solver()
s.add(Or(p, q))

s.push()
s.add(Not(p), Not(q))
assert s.check() == unsat
print("pushed contradiction: unsat")
s.pop()

assert s.check() != unsat
print("after pop: satisfiable again")

a, b = Bools("a b")
s2 = Solver()
s2.assert_and_track(Implies(a, b), "a_implies_b")
s2.assert_and_track(a, "a")
s2.assert_and_track(Not(b), "not_b")

assert s2.check() == unsat
core = sorted(str(c) for c in s2.unsat_core())
print("unsat core:", core)
