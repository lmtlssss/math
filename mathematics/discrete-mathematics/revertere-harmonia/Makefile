.PHONY: verify lean paper figures draft glean gate
LEAN ?= lean
GLEAN ?= glean
verify:
	python3 verification/verify.py --check
lean:
	LEAN=$(LEAN) bash lean/check.sh
paper:
	tectonic paper.tex
figures:
	cd figures && for f in meeting braid one lyre 00-cover; do tectonic $$f.tex; done
draft:
	cd ietf && xml2rfc --text --html draft-lmtlssss-glean-00.xml
glean:
	sh code/run.sh $(GLEAN)
	python3 code/refused.py $(GLEAN)
gate:
	scribed gate paper.tex
	scribed gate ietf/draft-lmtlssss-glean-00.xml
	scribed gate README.md
