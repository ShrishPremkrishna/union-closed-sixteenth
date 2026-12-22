PYTHON ?= python3
PARTS = profile transfer layers classification rejection
export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: check tests $(PARTS) pdf clean

check:                       # the checker used in the proof
	$(PYTHON) -I checks/check.py
tests: $(PARTS)              # finite tests, not part of the proof; use make -j5 tests
$(PARTS):
	$(PYTHON) -I checks/tests.py $@
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -interaction=nonstopmode -halt-on-error -outdir=../build sixteenth.tex
	cp build/sixteenth.pdf paper/sixteenth.pdf
clean:
	rm -rf build
