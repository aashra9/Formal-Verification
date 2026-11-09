# Autoformalization 2026

[![Lean](https://github.com/aashra9/Autoformalization-2026/actions/workflows/lean.yml/badge.svg)](https://github.com/aashra9/Autoformalization-2026/actions/workflows/lean.yml)
[![Notes](https://github.com/aashra9/Autoformalization-2026/actions/workflows/notes.yml/badge.svg)](https://github.com/aashra9/Autoformalization-2026/actions/workflows/notes.yml)

Course materials for **Elements of Mathematical Formalization and Auto-Formalization with Lean**, part of the Fields Academy Shared Graduate Course program.

The repository contains Lean 4 lecture code, LaTeX lecture notes, and the PDF slides distributed with the course.

## Repository layout

```
Lean Code/              Lean 4 project with the lecture files (lec01.lean … lec10.lean)
Lecture Notes/          LaTeX source for the course notes
  Files/Style/          Shared LaTeX style file
  Files/Bibliography/   BibTeX database
  Lectures/             Main Lectures.tex and built PDF
Fields Lecture Slides/  PDF slides for the lectures
```

## Prerequisites

- [Lean 4](https://lean-lang.org/) via `elan`
- [Lake](https://github.com/leanprover/lean4/tree/master/src/lake) (installed with Lean)
- A LaTeX distribution with `latexmk` and `pdflatex` (TeX Live or MacTeX)

The Lean project is pinned to:

- Lean `leanprover/lean4:v4.33.1`
- Mathlib `v4.33.1`

See `Lean Code/lean-toolchain` and `Lean Code/lake-manifest.json` for the exact versions.

## Building the Lean code

```bash
cd "Lean Code"
lake exe cache get   # download prebuilt Mathlib oleans (recommended)
lake build
```

The first build can take a long time if the Mathlib cache is unavailable. To check a single lecture file:

```bash
cd "Lean Code"
lake env lean lec01.lean
```

Current status: all ten lecture files build. `lec09.lean` intentionally contains a `sorry` as a teaching example, so the build reports one expected warning.

## Building the lecture notes

```bash
cd "Lecture Notes/Lectures"
latexmk -pdf Lectures.tex
```

The local `latexmkrc` puts auxiliary files and the PDF in `build/` and adds
`../Files/Style` to `TEXINPUTS` so that `\usepackage{course}` resolves. The
generated PDF is `Lecture Notes/Lectures/build/Lectures.pdf`. The tracked copy
at `Lecture Notes/Lectures/Lectures.pdf` is the published version and may lag
behind the source.

From the repository root you can also run:

```bash
make notes   # build the notes
make lean    # build the Lean project
make check   # build both
```

## Course resources

- [Fields course page](http://www.fields.utoronto.ca/activities/26-27/SGC-Lean)
- [Fields Shared Graduate Courses](https://www.fields.utoronto.ca/generalinfo/Shared-Graduate-Courses-Program)
- [Fields Centre for Mathematical AI](https://www.fields.utoronto.ca/centres/centre-mathematical-ai)
- [Fields LMS](https://lms.fields.utoronto.ca/)
- [Lecture recordings](https://www.youtube.com/playlist?list=PLPsAY2cid4Po)
- [Upstream course repository](https://github.com/khwilson/FormalizationCourse2026)

## Contributing

- Run `lake build` inside `Lean Code/` before committing Lean changes.
- Keep the build free of warnings apart from the documented `sorry` in `lec09.lean`.
- Rebuild the notes after editing `Lectures.tex` or `course.sty`.

## License

- The Lean code (`Lean Code/`) is released under the [MIT License](LICENSE).
- The lecture notes, slides, and other prose are released under
  [CC BY 4.0](LICENSE-CC-BY-4.0).

Please attribute the course materials to the authors when reusing them.
