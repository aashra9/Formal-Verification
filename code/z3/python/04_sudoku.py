"""Sudoku as SAT: a CNF encoding solved by a small DPLL procedure.

This is the layer below Z3: 729 Boolean variables, exactly-one constraints,
unit propagation, and backtracking.  The redundant at-most-one clauses for
rows, columns, and boxes are not needed for correctness, but they make unit
propagation strong enough to solve the classic puzzle with no search at all.
"""

from __future__ import annotations

PUZZLE = """\
530070000
600195000
098000060
800060003
400803001
700020006
060000280
000419005
000080079
"""

N = 9
VALUES = range(N)


def var(r: int, c: int, v: int) -> int:
    """Literal for 'cell (r, c) has value v + 1' (1-based, as in DIMACS)."""
    return (r * N + c) * N + v + 1


def build_cnf(clues: list[list[int]]) -> list[tuple[int, ...]]:
    clauses: list[tuple[int, ...]] = []

    def add(*literals: int) -> None:
        clauses.append(literals)

    # Every cell has at least one value and at most one value.
    for r in VALUES:
        for c in VALUES:
            add(*(var(r, c, v) for v in VALUES))
            for v in VALUES:
                for w in range(v + 1, N):
                    add(-var(r, c, v), -var(r, c, w))

    # Every value appears exactly once in each row, column, and box.
    # "At least once" is required; "at most once" is implied by the cell
    # constraints but is added because it strengthens propagation.
    groups = (
        [[var(r, c, v) for c in VALUES] for r in VALUES for v in VALUES]
        + [[var(r, c, v) for r in VALUES] for c in VALUES for v in VALUES]
        + [[var(3 * br + dr, 3 * bc + dc, v)
            for dr in range(3) for dc in range(3)]
           for br in range(3) for bc in range(3) for v in VALUES]
    )
    for group in groups:
        add(*group)
        for a in range(len(group)):
            for b in range(a + 1, len(group)):
                add(-group[a], -group[b])

    # Clues are unit clauses.
    for r in VALUES:
        for c in VALUES:
            if clues[r][c]:
                add(var(r, c, clues[r][c] - 1))

    return clauses


def propagate(clauses, assignment):
    """Unit propagation: extend the assignment or return None on conflict."""
    assignment = dict(assignment)
    while True:
        unit = None
        for clause in clauses:
            if any(assignment.get(lit) for lit in clause):
                continue
            open_lits = [lit for lit in clause if -lit not in assignment]
            if not open_lits:
                return None
            if len(open_lits) == 1:
                unit = open_lits[0]
                break
        if unit is None:
            return assignment
        assignment[unit] = True


def dpll(clauses, assignment=None, stats=None):
    """Depth-first search with unit propagation; returns a model or None."""
    if stats is None:
        stats = {"nodes": 0, "decisions": 0}
    stats["nodes"] += 1
    assignment = propagate(clauses, assignment or {})
    if assignment is None:
        return None

    target = None
    for clause in clauses:
        if any(assignment.get(lit) for lit in clause):
            continue
        open_lits = [lit for lit in clause if -lit not in assignment]
        if not open_lits:
            return None
        if target is None or len(open_lits) < len(target):
            target = open_lits
    if target is None:
        return assignment

    stats["decisions"] += 1
    for choice in (target[0], -target[0]):
        model = dpll(clauses, {**assignment, choice: True}, stats)
        if model is not None:
            return model
    return None


def read_grid(text: str) -> list[list[int]]:
    return [[int(ch) for ch in line] for line in text.splitlines() if line]


def solve(text: str) -> tuple[list[list[int]], dict[str, int]]:
    clues = read_grid(text)
    clauses = build_cnf(clues)
    print(f"{N * N * N} variables, {len(clauses)} clauses")
    stats: dict[str, int] = {"nodes": 0, "decisions": 0}
    model = dpll(clauses, stats=stats)
    assert model is not None, "puzzle should be satisfiable"
    print(f"search: {stats['nodes']} nodes, {stats['decisions']} decisions")
    solution = [[next(v + 1 for v in VALUES if model.get(var(r, c, v)))
                 for c in VALUES] for r in VALUES]
    return solution, stats


def check(solution: list[list[int]]) -> None:
    want = set(range(1, N + 1))
    for r in VALUES:
        assert set(solution[r]) == want
    for c in VALUES:
        assert {solution[r][c] for r in VALUES} == want
    for br in range(3):
        for bc in range(3):
            box = {solution[3 * br + dr][3 * bc + dc]
                   for dr in range(3) for dc in range(3)}
            assert box == want


if __name__ == "__main__":
    solution, stats = solve(PUZZLE)
    for row in solution:
        print(" ".join(map(str, row)))
    check(solution)
    print("solution checked")
