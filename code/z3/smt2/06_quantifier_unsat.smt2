; Quantifiers: root is a fixed point, but every node is assumed to move.
(set-logic AUFLIA)
(declare-sort Node 0)
(declare-fun parent (Node) Node)
(declare-const root Node)
(assert (= (parent root) root))
(assert (forall ((n Node)) (not (= (parent n) n))))
(check-sat)
