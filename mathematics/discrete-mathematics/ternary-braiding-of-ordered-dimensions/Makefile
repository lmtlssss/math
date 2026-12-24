.PHONY: verify lean paper plate
verify:
	python3 verification/verify.py
lean:
	bash lean/check.sh
paper:
	xelatex -halt-on-error -interaction=nonstopmode paper.tex
	xelatex -halt-on-error -interaction=nonstopmode paper.tex
plate:
	blender -b -P visual/build_scene.py
.PHONY: experiment glean typeset
glean:
	bash lean/glean.sh
experiment:
	bash experiment/run.sh
typeset:
	python3 compose.py
	$(MAKE) paper
