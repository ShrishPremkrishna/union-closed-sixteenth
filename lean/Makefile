# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst Sixteenth/%.lean,%,$(wildcard Sixteenth/*.lean))
o = $(patsubst %,$(OUT)/Sixteenth/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/Sixteenth/%.olean: Sixteenth/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/Sixteenth
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"

$(call o,Iso Smooth): $(call o,Cube)
$(call o,Core): $(call o,Statement)
$(call o,Down): $(call o,Core Smooth)
$(call o,Transfer): $(call o,Down)
$(call o,Check): $(call o,Iso)
$(call o,Sound): $(call o,Check Transfer)
$(call o,Layer): $(call o,Sound)
$(call o,DataLow DataMain DataFourth): $(call o,Check)
$(call o,Strict): $(call o,Layer)
$(call o,Cylinder): $(call o,Strict)
$(call o,Normal): $(call o,Cylinder)
$(call o,Main): $(call o,Layer DataLow DataMain DataFourth)
$(call o,Audit): $(call o,Main Final)
$(call o,Example): $(call o,Main Final)
$(call o,Chain): $(call o,Normal Main Numeric)
$(call o,Count): $(call o,Chain)
$(call o,Final): $(call o,Count MainStatement)
.PHONY: all
