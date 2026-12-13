SHELL := /bin/bash
.DEFAULT_GOAL := formal

OSS_CAD_SUITE_TAG ?= 2026-12-12
OSS_CAD_SUITE_IMAGE ?= ghcr.io/yosyshq/oss-cad-suite-build:$(OSS_CAD_SUITE_TAG)
DOCKER ?= docker

DAFNY ?= dafny
Z3 ?= z3
PYTHON ?= python3
DAFNY_VERSION ?= 4.11.0
Z3_SOLVER_VERSION ?= 5.5.0.0

EXAMPLES := $(sort $(foreach d,$(wildcard code/*/),$(if $(wildcard $(d)formal/*.sby),$(notdir $(patsubst %/,%,$(d))),)))

# Print the task names from the [tasks] section of one .sby file.
TASKS_AWK = awk '/^\[tasks\]/{found=1;next} /^\[/{if(found)exit} found && NF{print}'

.PHONY: formal list clean notes help check-demos pins dafny check-dafny z3 check-z3 audit-dafny versions test labs

formal:
	@set -euo pipefail; \
	tasks_of() { $(TASKS_AWK) "$$1"; }; \
	sby_for_task() { \
	  local ex="$$1" t="$$2" f; \
	  for f in code/"$$ex"/formal/*.sby; do \
	    if tasks_of "$$f" | grep -qx "$$t"; then echo "$$f"; return 0; fi; \
	  done; \
	  return 1; \
	}; \
	run_one() { \
	  local ex="$$1" task="$$2" sbypath sbyfile; \
	  sbypath="$$(sby_for_task "$$ex" "$$task")" || { echo "no .sby in code/$$ex/formal defines task '$$task'" >&2; exit 2; }; \
	  sbyfile="$$(basename "$$sbypath")"; \
	  echo "==> $$ex / $$task ($$sbyfile)"; \
	  if command -v sby >/dev/null 2>&1; then \
	    (cd "code/$$ex/formal" && sby -f "$$sbyfile" "$$task"); \
	  else \
	    $(DOCKER) run --rm -v "$(CURDIR)":/work -w "/work/code/$$ex/formal" $(OSS_CAD_SUITE_IMAGE) sby -f "$$sbyfile" "$$task"; \
	  fi; \
	}; \
	run_all() { \
	  local ex="$$1" f t; \
	  for f in code/"$$ex"/formal/*.sby; do \
	    for t in $$(tasks_of "$$f"); do \
	      case "$$t" in \
	        *buggy*|*demo*|*expected_fail*) \
	          echo "==> $$ex / $$t (skipped: demo/expected-fail; run explicitly with TASK=$$t)";; \
	        *) run_one "$$ex" "$$t";; \
	      esac; \
	    done; \
	  done; \
	}; \
	if [ -n "$(EXAMPLE)" ] && [ -n "$(TASK)" ]; then \
	  run_one "$(EXAMPLE)" "$(TASK)"; \
	elif [ -n "$(EXAMPLE)" ]; then \
	  run_all "$(EXAMPLE)"; \
	else \
	  for ex in $(EXAMPLES); do run_all "$$ex"; done; \
	fi

list:
	@for ex in $(EXAMPLES); do \
	  for f in code/$$ex/formal/*.sby; do \
	    $(TASKS_AWK) "$$f" | while read -r t; do echo "$$ex $$t"; done; \
	  done; \
	done

clean:
	find code -type d \( -name '_sby' -o -name '_pdr_tmp' -o -name '*_bmc*' -o -name '*_prove*' -o -name '*_cover*' -o -name '*.sby_*' \) -prune -exec rm -rf {} +
	find code -name 'status.sqlite' -delete
	find code -type d \( -name '__pycache__' -o -name '.venv' -o -name 'bin' -o -name 'obj' \) -prune -exec rm -rf {} +
	find code -name '*.pyc' -delete

# Demo tasks that `formal` skips must still fail/pass the way the notes claim.
check-demos:
	@set -euo pipefail; \
	expect_fail() { \
	  echo "==> $$1 / $$2 (expected to fail)"; \
	  if $(MAKE) --no-print-directory formal EXAMPLE="$$1" TASK="$$2" >/dev/null 2>&1; then \
	    echo "ERROR: $$1 / $$2 passed but was expected to fail" >&2; \
	    echo "       run: make formal EXAMPLE=$$1 TASK=$$2" >&2; \
	    exit 1; \
	  fi; \
	  echo "    ok: failed as expected"; \
	}; \
	expect_pass() { \
	  echo "==> $$1 / $$2 (expected to pass)"; \
	  if ! $(MAKE) --no-print-directory formal EXAMPLE="$$1" TASK="$$2" >/dev/null 2>&1; then \
	    echo "ERROR: $$1 / $$2 failed but was expected to pass" >&2; \
	    echo "       run: make formal EXAMPLE=$$1 TASK=$$2" >&2; \
	    exit 1; \
	  fi; \
	  echo "    ok: passed as expected"; \
	}; \
	expect_fail 01_counter_invariant bmc_buggy; \
	expect_fail 02_induction_strengthening bmc_buggy; \
	expect_fail 02_induction_strengthening prove_weak_expected_fail; \
	expect_pass 03_vacuity_demo prove_vacuous_demo; \
	expect_fail 03_vacuity_demo cover_blocked_demo

# Dafny: verify all examples except the expected failures and the audit demo.
dafny:
	@set -euo pipefail; \
	for f in $$(find code/dafny -name '*.dfy' ! -path '*/06_failures/*' ! -path '*/07_soundness/*' | sort); do \
	  echo "==> $$f"; \
	  $(DAFNY) verify "$$f"; \
	done

# Failure examples must not verify.
check-dafny:
	@set -euo pipefail; \
	for f in $$(find code/dafny/06_failures -name '*.dfy' | sort); do \
	  echo "==> $$f (expected to fail)"; \
	  if $(DAFNY) verify "$$f" >/dev/null 2>&1; then \
	    echo "ERROR: $$f verified but was expected to fail" >&2; \
	    exit 1; \
	  fi; \
	  echo "    ok: failed as expected"; \
	done

# The audit demo verifies only with warnings allowed, and audit must report them.
audit-dafny:
	@set -euo pipefail; \
	echo "==> dafny verify --allow-warnings"; \
	$(DAFNY) verify --allow-warnings code/dafny/07_soundness/audit_assume.dfy; \
	echo "==> dafny audit"; \
	$(DAFNY) audit code/dafny/07_soundness/audit_assume.dfy

# Z3: run every SMT-LIB file and every Python example.
z3:
	@set -euo pipefail; \
	for f in $$(find code/z3/smt2 -name '*.smt2' | sort); do \
	  echo "==> $$f"; \
	  $(Z3) "$$f" >/dev/null; \
	done; \
	for f in $$(find code/z3/python -name '*.py' | sort); do \
	  echo "==> $$f"; \
	  $(PYTHON) "$$f"; \
	done

# Compare each SMT-LIB result against its .expected file.
check-z3:
	@set -euo pipefail; \
	for f in $$(find code/z3/smt2 -name '*.smt2' | sort); do \
	  exp="$${f%.smt2}.expected"; \
	  if [ ! -f "$$exp" ]; then \
	    echo "ERROR: missing expected result file $$exp" >&2; \
	    exit 1; \
	  fi; \
	  want="$$(tr -d '[:space:]' < "$$exp")"; \
	  got="$$($(Z3) "$$f" 2>/dev/null | grep -m1 -E '^(sat|unsat|unknown)$$' || true)"; \
	  if [ "$$got" != "$$want" ]; then \
	    echo "ERROR: $$f: got '$$got', expected '$$want'" >&2; \
	    exit 1; \
	  fi; \
	  echo "    ok: $$f -> $$got"; \
	done

versions:
	@echo "sby:    $$(sby --version 2>/dev/null | head -1 || echo missing)"
	@echo "yosys:  $$(yosys -V 2>/dev/null || echo missing)"
	@echo "dafny:  $$($(DAFNY) --version 2>/dev/null || echo missing)"
	@echo "z3:     $$($(Z3) --version 2>/dev/null || echo missing)"
	@echo "python: $$($(PYTHON) --version 2>/dev/null || echo missing)"

# Run every check that the local toolchain can support.
test: formal check-demos dafny check-dafny audit-dafny z3 check-z3

# The image tag and the non-RTL tool versions appear in several files;
# keep them in sync.
pins:
	@set -euo pipefail; \
	want="$(OSS_CAD_SUITE_IMAGE)"; \
	for f in docker/Dockerfile .github/workflows/formal.yml; do \
	  grep -qF "$$want" "$$f" || { echo "$$f does not pin $$want" >&2; exit 1; }; \
	done; \
	for f in .github/workflows/dafny.yml .github/workflows/labs.yml; do \
	  grep -qF "dafny-version: \"$(DAFNY_VERSION)\"" "$$f" || \
	    { echo "$$f does not pin Dafny $(DAFNY_VERSION)" >&2; exit 1; }; \
	done; \
	grep -qF "z3-solver==$(Z3_SOLVER_VERSION)" code/z3/requirements.txt || \
	  { echo "code/z3/requirements.txt does not pin z3-solver $(Z3_SOLVER_VERSION)" >&2; exit 1; }; \
	echo "toolchain pins consistent: $$want, Dafny $(DAFNY_VERSION), z3-solver $(Z3_SOLVER_VERSION)"

# latexmk's shebang is `#!/usr/bin/env perl`; a non-system perl earlier on
# PATH can crash it. Prefer the system perl for the notes build.
notes:
	cd Lecture-Notes && PATH="/usr/bin:$$PATH" latexmk -pdf Lecture-Notes.tex

# Tau lab notebooks: execute every code cell and check its expected result.
labs:
	$(PYTHON) scripts/run_tau_labs.py $(if $(LAB),labs/tau/$(LAB)*.tau,labs/tau)

help:
	@echo "Targets:"
	@echo "  make formal                        run all non-demo Sby tasks"
	@echo "  make formal EXAMPLE=<ex>           run all non-demo tasks of one example"
	@echo "  make formal EXAMPLE=<ex> TASK=<t>  run one task"
	@echo "  make list                          list example/task pairs"
	@echo "  make check-demos                   run demo tasks and assert their expected outcome"
	@echo "  make dafny                         verify the Dafny examples"
	@echo "  make check-dafny                   assert the Dafny failure examples fail"
	@echo "  make audit-dafny                   run the assume/axiom audit demo"
	@echo "  make z3                            run the SMT-LIB and Python Z3 examples"
	@echo "  make check-z3                      assert the SMT-LIB expected results"
	@echo "  make versions                      print local tool versions"
	@echo "  make test                          run formal, demo, Dafny, and Z3 checks"
	@echo "  make pins                          check the toolchain image pin is consistent"
	@echo "  make notes                         build Lecture-Notes/build/Lecture-Notes.pdf"
	@echo "  make labs                          run and check the Tau lab notebooks"
	@echo "  make clean                         remove generated build/Sby artifacts"
