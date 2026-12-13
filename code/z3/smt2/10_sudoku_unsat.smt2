; A 9x9 Sudoku as a constraint problem.  cRC is the value at row R, column C.
(set-logic QF_LIA)

; 81 integer cells, one line per row.
(declare-const c00 Int) (declare-const c01 Int) (declare-const c02 Int) (declare-const c03 Int) (declare-const c04 Int) (declare-const c05 Int) (declare-const c06 Int) (declare-const c07 Int) (declare-const c08 Int)
(declare-const c10 Int) (declare-const c11 Int) (declare-const c12 Int) (declare-const c13 Int) (declare-const c14 Int) (declare-const c15 Int) (declare-const c16 Int) (declare-const c17 Int) (declare-const c18 Int)
(declare-const c20 Int) (declare-const c21 Int) (declare-const c22 Int) (declare-const c23 Int) (declare-const c24 Int) (declare-const c25 Int) (declare-const c26 Int) (declare-const c27 Int) (declare-const c28 Int)
(declare-const c30 Int) (declare-const c31 Int) (declare-const c32 Int) (declare-const c33 Int) (declare-const c34 Int) (declare-const c35 Int) (declare-const c36 Int) (declare-const c37 Int) (declare-const c38 Int)
(declare-const c40 Int) (declare-const c41 Int) (declare-const c42 Int) (declare-const c43 Int) (declare-const c44 Int) (declare-const c45 Int) (declare-const c46 Int) (declare-const c47 Int) (declare-const c48 Int)
(declare-const c50 Int) (declare-const c51 Int) (declare-const c52 Int) (declare-const c53 Int) (declare-const c54 Int) (declare-const c55 Int) (declare-const c56 Int) (declare-const c57 Int) (declare-const c58 Int)
(declare-const c60 Int) (declare-const c61 Int) (declare-const c62 Int) (declare-const c63 Int) (declare-const c64 Int) (declare-const c65 Int) (declare-const c66 Int) (declare-const c67 Int) (declare-const c68 Int)
(declare-const c70 Int) (declare-const c71 Int) (declare-const c72 Int) (declare-const c73 Int) (declare-const c74 Int) (declare-const c75 Int) (declare-const c76 Int) (declare-const c77 Int) (declare-const c78 Int)
(declare-const c80 Int) (declare-const c81 Int) (declare-const c82 Int) (declare-const c83 Int) (declare-const c84 Int) (declare-const c85 Int) (declare-const c86 Int) (declare-const c87 Int) (declare-const c88 Int)

; Domain: every cell holds a value from 1 to 9.
(assert (and (<= 1 c00) (<= c00 9) (<= 1 c01) (<= c01 9) (<= 1 c02) (<= c02 9) (<= 1 c03) (<= c03 9) (<= 1 c04) (<= c04 9) (<= 1 c05) (<= c05 9) (<= 1 c06) (<= c06 9) (<= 1 c07) (<= c07 9) (<= 1 c08) (<= c08 9)))
(assert (and (<= 1 c10) (<= c10 9) (<= 1 c11) (<= c11 9) (<= 1 c12) (<= c12 9) (<= 1 c13) (<= c13 9) (<= 1 c14) (<= c14 9) (<= 1 c15) (<= c15 9) (<= 1 c16) (<= c16 9) (<= 1 c17) (<= c17 9) (<= 1 c18) (<= c18 9)))
(assert (and (<= 1 c20) (<= c20 9) (<= 1 c21) (<= c21 9) (<= 1 c22) (<= c22 9) (<= 1 c23) (<= c23 9) (<= 1 c24) (<= c24 9) (<= 1 c25) (<= c25 9) (<= 1 c26) (<= c26 9) (<= 1 c27) (<= c27 9) (<= 1 c28) (<= c28 9)))
(assert (and (<= 1 c30) (<= c30 9) (<= 1 c31) (<= c31 9) (<= 1 c32) (<= c32 9) (<= 1 c33) (<= c33 9) (<= 1 c34) (<= c34 9) (<= 1 c35) (<= c35 9) (<= 1 c36) (<= c36 9) (<= 1 c37) (<= c37 9) (<= 1 c38) (<= c38 9)))
(assert (and (<= 1 c40) (<= c40 9) (<= 1 c41) (<= c41 9) (<= 1 c42) (<= c42 9) (<= 1 c43) (<= c43 9) (<= 1 c44) (<= c44 9) (<= 1 c45) (<= c45 9) (<= 1 c46) (<= c46 9) (<= 1 c47) (<= c47 9) (<= 1 c48) (<= c48 9)))
(assert (and (<= 1 c50) (<= c50 9) (<= 1 c51) (<= c51 9) (<= 1 c52) (<= c52 9) (<= 1 c53) (<= c53 9) (<= 1 c54) (<= c54 9) (<= 1 c55) (<= c55 9) (<= 1 c56) (<= c56 9) (<= 1 c57) (<= c57 9) (<= 1 c58) (<= c58 9)))
(assert (and (<= 1 c60) (<= c60 9) (<= 1 c61) (<= c61 9) (<= 1 c62) (<= c62 9) (<= 1 c63) (<= c63 9) (<= 1 c64) (<= c64 9) (<= 1 c65) (<= c65 9) (<= 1 c66) (<= c66 9) (<= 1 c67) (<= c67 9) (<= 1 c68) (<= c68 9)))
(assert (and (<= 1 c70) (<= c70 9) (<= 1 c71) (<= c71 9) (<= 1 c72) (<= c72 9) (<= 1 c73) (<= c73 9) (<= 1 c74) (<= c74 9) (<= 1 c75) (<= c75 9) (<= 1 c76) (<= c76 9) (<= 1 c77) (<= c77 9) (<= 1 c78) (<= c78 9)))
(assert (and (<= 1 c80) (<= c80 9) (<= 1 c81) (<= c81 9) (<= 1 c82) (<= c82 9) (<= 1 c83) (<= c83 9) (<= 1 c84) (<= c84 9) (<= 1 c85) (<= c85 9) (<= 1 c86) (<= c86 9) (<= 1 c87) (<= c87 9) (<= 1 c88) (<= c88 9)))

; Rows: every row contains nine distinct values.
(assert (distinct c00 c01 c02 c03 c04 c05 c06 c07 c08))
(assert (distinct c10 c11 c12 c13 c14 c15 c16 c17 c18))
(assert (distinct c20 c21 c22 c23 c24 c25 c26 c27 c28))
(assert (distinct c30 c31 c32 c33 c34 c35 c36 c37 c38))
(assert (distinct c40 c41 c42 c43 c44 c45 c46 c47 c48))
(assert (distinct c50 c51 c52 c53 c54 c55 c56 c57 c58))
(assert (distinct c60 c61 c62 c63 c64 c65 c66 c67 c68))
(assert (distinct c70 c71 c72 c73 c74 c75 c76 c77 c78))
(assert (distinct c80 c81 c82 c83 c84 c85 c86 c87 c88))

; Columns.
(assert (distinct c00 c10 c20 c30 c40 c50 c60 c70 c80))
(assert (distinct c01 c11 c21 c31 c41 c51 c61 c71 c81))
(assert (distinct c02 c12 c22 c32 c42 c52 c62 c72 c82))
(assert (distinct c03 c13 c23 c33 c43 c53 c63 c73 c83))
(assert (distinct c04 c14 c24 c34 c44 c54 c64 c74 c84))
(assert (distinct c05 c15 c25 c35 c45 c55 c65 c75 c85))
(assert (distinct c06 c16 c26 c36 c46 c56 c66 c76 c86))
(assert (distinct c07 c17 c27 c37 c47 c57 c67 c77 c87))
(assert (distinct c08 c18 c28 c38 c48 c58 c68 c78 c88))

; Boxes.
(assert (distinct c00 c01 c02 c10 c11 c12 c20 c21 c22))
(assert (distinct c03 c04 c05 c13 c14 c15 c23 c24 c25))
(assert (distinct c06 c07 c08 c16 c17 c18 c26 c27 c28))
(assert (distinct c30 c31 c32 c40 c41 c42 c50 c51 c52))
(assert (distinct c33 c34 c35 c43 c44 c45 c53 c54 c55))
(assert (distinct c36 c37 c38 c46 c47 c48 c56 c57 c58))
(assert (distinct c60 c61 c62 c70 c71 c72 c80 c81 c82))
(assert (distinct c63 c64 c65 c73 c74 c75 c83 c84 c85))
(assert (distinct c66 c67 c68 c76 c77 c78 c86 c87 c88))

; Clues.
(assert (= c00 5)) (assert (= c01 3)) (assert (= c04 7)) (assert (= c10 6)) (assert (= c13 1)) (assert (= c14 9))
(assert (= c15 5)) (assert (= c21 9)) (assert (= c22 8)) (assert (= c27 6)) (assert (= c30 8)) (assert (= c34 6))
(assert (= c38 3)) (assert (= c40 4)) (assert (= c43 8)) (assert (= c45 3)) (assert (= c48 1)) (assert (= c50 7))
(assert (= c54 2)) (assert (= c58 6)) (assert (= c61 6)) (assert (= c66 2)) (assert (= c67 8)) (assert (= c73 4))
(assert (= c74 1)) (assert (= c75 9)) (assert (= c78 5)) (assert (= c84 8)) (assert (= c87 7)) (assert (= c88 9))

; A second 5 in row 0 makes the puzzle unsatisfiable.
(assert (= c02 5))

(check-sat)
