PYTHON ?= python3
TECTONIC ?= tectonic
TEX_FLAGS ?=
SOURCE_DATE_EPOCH ?= 1797703200
export SOURCE_DATE_EPOCH

.PHONY: paper checks exhibits

paper:
	mkdir -p build
	$(TECTONIC) $(TEX_FLAGS) --keep-logs --outdir build paper.tex
	cp build/paper.pdf paper.pdf

checks:
	"$(PYTHON)" -I -S -B check_periodic.py
	"$(PYTHON)" -I -S -B check.py

exhibits:
	"$(PYTHON)" -I -S -B check.py --table
