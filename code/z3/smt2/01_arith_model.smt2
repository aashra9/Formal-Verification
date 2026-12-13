; Linear integer arithmetic: find a model of a small constraint system.
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (= (+ x y) 10))
(assert (> y 4))
(check-sat)
(get-model)
