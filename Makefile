SHELL := /bin/bash
.DEFAULT_GOAL := formal

OSS_CAD_SUITE_IMAGE ?= ghcr.io/yosyshq/oss-cad-suite-build:2024-05-01
DOCKER ?= docker

EXAMPLES := $(sort $(foreach d,$(wildcard code/*/),$(if $(wildcard $(d)formal/*.sby),$(notdir $(patsubst %/,%,$(d))),)))

# Print the task names from the [tasks] section of one .sby file.
TASKS_AWK = awk '/^\[tasks\]/{found=1;next} /^\[/{if(found)exit} found && NF{print}'

.PHONY: formal list clean notes help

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

# latexmk's shebang is `#!/usr/bin/env perl`; a non-system perl earlier on
# PATH can crash it. Prefer the system perl for the notes build.
notes:
	cd Lecture-Notes && PATH="/usr/bin:$$PATH" latexmk -pdf main.tex

help:
	@echo "Targets:"
	@echo "  make formal                        run all non-demo Sby tasks"
	@echo "  make formal EXAMPLE=<ex>           run all non-demo tasks of one example"
	@echo "  make formal EXAMPLE=<ex> TASK=<t>  run one task"
	@echo "  make list                          list example/task pairs"
	@echo "  make notes                         build Lecture-Notes/build/main.pdf"
	@echo "  make clean                         remove generated Sby work directories"
