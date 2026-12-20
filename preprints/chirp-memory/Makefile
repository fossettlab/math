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
	"$(PYTHON)" -B -m hierarchy.summarize
	"$(PYTHON)" -I -S -B hierarchy/audit/replay.py

exhibits:
	"$(PYTHON)" -B exhibits.py

.PHONY: dense compare verify regenerate

verify:
	"$(PYTHON)" -B -m hierarchy.audit.verify

regenerate:
	"$(PYTHON)" -B -m hierarchy.audit.verify --regenerate
	"$(PYTHON)" -B -m hierarchy.audit.replay --export > build/proposals.json
	cmp hierarchy/audit/proposals.json build/proposals.json

dense:
	mkdir -p build
	"$(PYTHON)" -B -m hierarchy.check_family > build/counts.csv
	"$(PYTHON)" -B -m hierarchy.certify_three > build/witnesses.json
	"$(PYTHON)" -B -m hierarchy.check_products > build/products.json

compare:
	cmp hierarchy/counts.csv build/counts.csv
	cmp hierarchy/witnesses.json build/witnesses.json
	cmp hierarchy/products.json build/products.json
