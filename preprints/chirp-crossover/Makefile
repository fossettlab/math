PYTHON ?= python3
.PHONY: paper checks reproduce verify
paper:
	latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=build paper.tex
verify:
	shasum -a 256 -c SHA256SUMS
checks:
	$(PYTHON) check_order.py
	$(PYTHON) check_trace.py
	$(PYTHON) check_sampled_comparison.py
reproduce: checks
	mkdir -p build
	cp check_profile.py check_crossover.py table.py figure.py build/
	cd build && $(PYTHON) check_profile.py > finite.txt && $(PYTHON) table.py && $(PYTHON) figure.py
	cmp table.tex build/table.tex
