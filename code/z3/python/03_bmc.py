"""A tiny BMC engine built with the Z3 Python API.

The design is a 3-bit counter.  The buggy version wraps at 7, so state 7 is
reachable; the fixed version wraps at 6, so state 7 is unreachable.

Run: python3 code/z3/python/03_bmc.py
"""

from z3 import BitVec, BitVecVal, If, Solver, sat, unsat

WIDTH = 3


def step_buggy(s):
    return If(s == BitVecVal(7, WIDTH), BitVecVal(0, WIDTH), s + 1)


def step_fixed(s):
    return If(s == BitVecVal(6, WIDTH), BitVecVal(0, WIDTH), s + 1)


def bmc(step, depth, bad):
    states = [BitVec(f"s{i}", WIDTH) for i in range(depth + 1)]
    solver = Solver()
    solver.add(states[0] == 0)
    for i in range(depth):
        solver.add(states[i + 1] == step(states[i]))
    solver.add(states[depth] == bad)

    result = solver.check()
    if result == sat:
        model = solver.model()
        return result, [model.eval(s).as_long() for s in states]
    return result, None


result, trace = bmc(step_buggy, 7, 7)
assert result == sat, "the buggy counter should reach state 7"
print("buggy depth 7: sat", trace)

result, _ = bmc(step_fixed, 7, 7)
assert result == unsat, "the fixed counter must not reach state 7"
print("fixed depth 7: unsat")
