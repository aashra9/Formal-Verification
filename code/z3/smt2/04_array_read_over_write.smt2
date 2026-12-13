; Arrays: read-over-write.  The negation is unsatisfiable.
(set-logic QF_AUFBV)
(declare-const a (_ BitVec 4))
(declare-const d (_ BitVec 8))
(declare-const mem (Array (_ BitVec 4) (_ BitVec 8)))
(assert (not (= (select (store mem a d) a) d)))
(check-sat)
