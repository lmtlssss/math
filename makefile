CXX       ?= g++
BOOST_INC := $(shell [ -d /opt/homebrew/include/boost ] && echo -I/opt/homebrew/include)
CXXFLAGS  := -O3 -std=c++17 -Wall -Wextra $(BOOST_INC)
LEAN      ?= $(shell [ -x /private/tmp/lean-4.35.0/bin/lean ] && echo /private/tmp/lean-4.35.0/bin/lean || echo lean)
LAKE      ?= $(shell [ -x /private/tmp/lean-4.35.0/bin/lake ] && echo /private/tmp/lean-4.35.0/bin/lake || echo lake)

BUILD_DIR := build

VERIFY_FULL_SRC := mathematics/discrete-mathematics/two-stage-addition/verify_full.cpp
CHECK_SMALL_SRC := mathematics/discrete-mathematics/bounded-tap-span-counting/check_small.cpp
FRONTIER_SRC    := mathematics/discrete-mathematics/bounded-tap-span-counting/frontier.cpp

LEAN_ROOT_REVERTERE := mathematics/discrete-mathematics/revertere-harmonia/lean
LEAN_ROOT_TERNARY := mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean
LEAN_ROOT_ABILITESOPHI := mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean
LEAN_ROOT_SPECTRAL  := mathematics/discrete-mathematics/spectral-twins-contraction/lean
LEAN_ROOT_THREE_BIT := mathematics/discrete-mathematics/three-bit-cyclic-inversion/lean
LEAN_ROOT_UNIFIER   := mathematics/discrete-mathematics/unifier/lean
LEAN_ROOT_WINDING   := mathematics/discrete-mathematics/winding-and-mirrored/lean

.PHONY: all verify_full check_small frontier test lean-reverse-uno lean-spectral-twins lean-three-bit lean-unifier lean-winding lean-abilitesophi lean-ternary lean-revertere lean-all lean-toolchains clean

all: verify_full check_small frontier

verify_full: $(BUILD_DIR)/verify_full

$(BUILD_DIR)/verify_full: $(VERIFY_FULL_SRC)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $(VERIFY_FULL_SRC) -o $@

check_small: $(BUILD_DIR)/check_small

$(BUILD_DIR)/check_small: $(CHECK_SMALL_SRC) $(FRONTIER_SRC)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $(CHECK_SMALL_SRC) -o $@

frontier: $(BUILD_DIR)/frontier

$(BUILD_DIR)/frontier: $(FRONTIER_SRC)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $(FRONTIER_SRC) -o $@

test: all lean-reverse-uno lean-toolchains
	./$(BUILD_DIR)/verify_full > $(BUILD_DIR)/verify_full.out.json
	grep -q '"status":"PASS"' $(BUILD_DIR)/verify_full.out.json
	./$(BUILD_DIR)/check_small > $(BUILD_DIR)/check_small.out.json
	grep -q '"all_equal":true' $(BUILD_DIR)/check_small.out.json
	./$(BUILD_DIR)/frontier 16 10 12 4 7 9 1 2000000 5 > $(BUILD_DIR)/frontier.out.json
	grep -q '"complete":true' $(BUILD_DIR)/frontier.out.json
	@echo "all native math verification targets passed"

lean-reverse-uno:
	$(LEAN) -DwarningAsError=true proofs/lean/reverse_uno.lean

lean-toolchains:
	@for root in $(LEAN_ROOT_SPECTRAL) $(LEAN_ROOT_THREE_BIT) $(LEAN_ROOT_UNIFIER) $(LEAN_ROOT_WINDING) $(LEAN_ROOT_ABILITESOPHI) $(LEAN_ROOT_TERNARY) $(LEAN_ROOT_REVERTERE); do \
		tc=$$(cat "$$root/lean-toolchain" | tr -d '[:space:]'); \
		test "$$tc" = "leanprover/lean4:v4.35.0" || (echo "toolchain mismatch in $$root: $$tc"; exit 1); \
	done
	@echo "all 7 lean project roots pinned to leanprover/lean4:v4.35.0"

lean-spectral-twins:
	cd $(LEAN_ROOT_SPECTRAL) && $(LAKE) build SpectralTwins && $(LAKE) env $(LEAN) -DwarningAsError=true AxiomCheck.lean

lean-three-bit:
	cd $(LEAN_ROOT_THREE_BIT) && $(LAKE) build LeanPapers

lean-unifier:
	cd $(LEAN_ROOT_UNIFIER) && $(LAKE) build Unifier && $(LAKE) env $(LEAN) -DwarningAsError=true AxiomCheck.lean

lean-winding:
	cd $(LEAN_ROOT_WINDING) && $(LAKE) build Winding && $(LAKE) env $(LEAN) -DwarningAsError=true AxiomCheck.lean

lean-abilitesophi:
	bash "$(LEAN_ROOT_ABILITESOPHI)/check.sh"

lean-ternary:
	bash "$(LEAN_ROOT_TERNARY)/check.sh"

lean-revertere:
	LEAN="$(LEAN)" bash "$(LEAN_ROOT_REVERTERE)/check.sh"
	@set -eu; work=$$(mktemp -d); trap 'rm -rf "$$work"' EXIT; \
	  "$(LEAN)" -DwarningAsError=true -R "$(LEAN_ROOT_REVERTERE)" -o "$$work/Revertere.olean" "$(LEAN_ROOT_REVERTERE)/Revertere.lean" > "$$work/axioms"; \
	  LEAN_PATH="$$work" "$(LEAN)" -DwarningAsError=true proofs/lean/question.lean

lean-all: lean-revertere lean-ternary lean-abilitesophi lean-reverse-uno lean-toolchains lean-spectral-twins lean-three-bit lean-unifier lean-winding

clean:
	rm -rf $(BUILD_DIR)
