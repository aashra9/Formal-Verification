# Toolchain

This document records the versions used for the evidence in
`docs/verification-plan.md` and `docs/program-and-solver-plan.md`, plus the
recommended way to install each tool.

## Versions

| Tool | Version used locally | Used by |
|---|---|---|
| SBY (SymbiYosys) | 0.71 | RTL proofs, `make formal` |
| Yosys | 0.71+post | RTL elaboration, `sby` |
| Z3 | 5.5.0 | `smtbmc`, Z3/SMT-LIB examples |
| z3-solver (Python) | 5.5.0.0 | `code/z3/python/` |
| Dafny | 4.11.0 | `code/dafny/` |
| Python | 3.14.5 | Z3 Python examples |
| TeX Live | 2026 | `make notes` |

CI pins the OSS CAD Suite image tag (see `OSS_CAD_SUITE_TAG` in the `Makefile`),
Dafny 4.11.0 (`.github/workflows/dafny.yml`), and `z3-solver==5.5.0.0`
(`code/z3/requirements.txt`).

## Installing

### OSS CAD Suite / SBY

Preferred: use the pinned container image from the `Makefile`, or install
[OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build) and put its
`bin/` on `PATH`.

Check:

```bash
sby --version
yosys -V
```

### Dafny

Dafny 4.x requires a .NET runtime.  Install from
[dafny.org](https://dafny.org/) or your package manager, then check:

```bash
dafny --version
```

The examples use the Dafny 4 syntax (`dafny verify <file>`), not the older
Dafny 3 CLI.

### Z3

For the SMT-LIB examples, any recent Z3 binary works:

```bash
z3 --version
```

For the Python examples:

```bash
python3 -m pip install -r code/z3/requirements.txt
python3 -c "import z3; print(z3.get_version_string())"
```

### Notes

```bash
latexmk --version
```

On macOS, `make notes` prefers the system Perl (`/usr/bin`) because
`latexmk`'s shebang is `#!/usr/bin/env perl`.

## Version reporting

```bash
make versions
```

This prints the locally detected `sby`, `yosys`, `dafny`, `z3`, and `python`
versions.  `make pins` checks that the OSS CAD Suite image tag is consistent
across the `Makefile`, `docker/Dockerfile`, and `.github/workflows/formal.yml`,
and that `.github/workflows/dafny.yml` and `code/z3/requirements.txt` pin the
Dafny and `z3-solver` versions recorded in the `Makefile`.
