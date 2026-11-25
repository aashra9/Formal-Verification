# Autoformalization 2026

[![Lean](https://github.com/aashra9/Autoformalization-2026/actions/workflows/lean.yml/badge.svg)](https://github.com/aashra9/Autoformalization-2026/actions/workflows/lean.yml)
[![Notes](https://github.com/aashra9/Autoformalization-2026/actions/workflows/notes.yml/badge.svg)](https://github.com/aashra9/Autoformalization-2026/actions/workflows/notes.yml)

Course materials for **Elements of Mathematical Formalization and Auto-Formalization with Lean**, part of the Fields Academy Shared Graduate Course program.

The repository contains Lean 4 lecture code, lecture notes, and the course slides.

## Repository layout

```
Lean-Code/              Lean 4 project: lec01–lec10, groups, finitematroid*
Lecture-Notes/          LaTeX source for the course notes
  Files/Style/          Shared LaTeX style file
  Files/Bibliography/   BibTeX database
  Lectures/             Main Lectures.tex and built PDF
Fields-Lecture-Slides/  PDF slides for the lectures
```

Local-only recordings, reference links, and external course checkouts under
`Recordings/`, `Eric-Klivans-2026/`, and `PIMS2026/` are ignored by Git.

## Prerequisites

- [Lean 4](https://lean-lang.org/) via `elan` (includes Lake)
- A LaTeX distribution with `latexmk`, `pdflatex`, `biber`, and `makeindex` (TeX Live or MacTeX)

The Lean project is pinned in `Lean-Code/lean-toolchain` and
`Lean-Code/lake-manifest.json` to Lean and Mathlib `v4.33.1`.

## Building the Lean code

```bash
cd "Lean-Code"
lake exe cache get   # download prebuilt Mathlib oleans (recommended)
lake build
```

The first build can take a long time if the Mathlib cache is unavailable. To check a single lecture file:

```bash
cd "Lean-Code"
lake env lean lec01.lean
```

All fourteen Lean files build, including the three matroid examples and the home-grown group example. There are no `sorry`s.

## Building the lecture notes

```bash
cd "Lecture-Notes/Lectures"
latexmk -pdf Lectures.tex
```

The local `latexmkrc` puts auxiliary files and the PDF in `build/` and adds
`../Files/Style` to `TEXINPUTS` so that `\usepackage{course}` resolves. The
generated PDF is `Lecture-Notes/Lectures/build/Lectures.pdf`. The tracked copy
at `Lecture-Notes/Lectures/Lectures.pdf` is the published version; copy the
build output there deliberately when publishing notes.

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

- Run `lake build` inside `Lean-Code/` before committing Lean changes.
- Keep the build free of warnings.
- Rebuild the notes after editing `Lectures.tex` or `course.sty`.
- The `opencode` image pins `@opencode/cli@2.4.1`; the `node:22-slim` base tag
  floats intentionally to receive security updates.

## CI trust model

- Workflows use third-party actions by mutable tag: `actions/checkout@v4`,
  `leanprover/lean-action@v1`, `xu-cheng/latex-action@v4`, and
  `actions/upload-artifact@v4`.
- Review these tags when changing permissions; pinning them to commit SHAs is
  recommended for hardened CI.

## License

- The Lean code (`Lean-Code/`) is released under the [MIT License](LICENSE).
- The lecture notes, slides, and other prose are released under
  [CC BY 4.0](LICENSE-CC-BY-4.0).

Please attribute the course materials to the authors when reusing them.
