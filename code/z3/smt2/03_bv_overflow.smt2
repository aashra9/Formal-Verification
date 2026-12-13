; Bit-vector overflow: find 8-bit values whose unsigned sum wraps around.
(set-logic QF_BV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(assert (bvult (bvadd a b) a))
(check-sat)
(get-value (a b))
