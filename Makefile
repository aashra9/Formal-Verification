.PHONY: lean cache notes check clean

lean:
	cd "Lean-Code" && lake build

cache:
	cd "Lean-Code" && lake exe cache get

notes:
	cd "Lecture-Notes/Lectures" && latexmk -pdf Lectures.tex

check: lean notes

clean:
	cd "Lean-Code" && lake clean
	cd "Lecture-Notes/Lectures" && latexmk -C
