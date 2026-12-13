SHELL := /bin/bash
.DEFAULT_GOAL := formal

OSS_CAD_SUITE_TAG ?= 2026-12-12
OSS_CAD_SUITE_IMAGE ?= ghcr.io/yosyshq/oss-cad-suite-build:$(OSS_CAD_SUITE_TAG)
DOCKER ?= docker

EXAMPLES := $(sort $(foreach d,$(wildcard code/*/),$(if $(wildcard $(d)formal/*.sby),$(notdir $(patsubst %/,%,$(d))),)))

# Print the task names from the [tasks] section of one .sby file.
TASKS_AWK = awk '/^\[tasks\]/{found=1;next} /^\[/{if(found)exit} found && NF{print}'

.PHONY: formal list clean notes help check-demos pins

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

# The image tag appears in several files; keep them in sync.
pins:
	@set -euo pipefail; \
	want="$(OSS_CAD_SUITE_IMAGE)"; \
	for f in docker/Dockerfile .github/workflows/formal.yml; do \
	  grep -qF "$$want" "$$f" || { echo "$$f does not pin $$want" >&2; exit 1; }; \
	done; \
	echo "toolchain pin consistent: $$want"

# latexmk's shebang is `#!/usr/bin/env perl`; a non-system perl earlier on
# PATH can crash it. Prefer the system perl for the notes build.
notes:
	cd Lecture-Notes && PATH="/usr/bin:$$PATH" latexmk -pdf Lecture-Notes.tex

help:
	@echo "Targets:"
	@echo "  make formal                        run all non-demo Sby tasks"
	@echo "  make formal EXAMPLE=<ex>           run all non-demo tasks of one example"
	@echo "  make formal EXAMPLE=<ex> TASK=<t>  run one task"
	@echo "  make list                          list example/task pairs"
	@echo "  make check-demos                   run demo tasks and assert their expected outcome"
	@echo "  make pins                          check the toolchain image pin is consistent"
	@echo "  make notes                         build Lecture-Notes/build/Lecture-Notes.pdf"
	@echo "  make clean                         remove generated Sby work directories"
