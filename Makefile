# Loquat build entry points. dune builds the theories (dune-project and
# theories/dune); this file only wraps it and the toolchain scripts.

ROOT_DIR := $(abspath .)
OPAM_SWITCH ?= $(ROOT_DIR)

ifneq ($(wildcard $(OPAM_SWITCH)/_opam),)
OPAM_EXEC ?= opam exec --switch=$(OPAM_SWITCH) --
else
OPAM_EXEC ?=
endif

.PHONY: all build setup toolchain-check verify lock clean distclean

all: build

# -j4 keeps the build within the memory cap of the machines it runs on.
build:
	$(OPAM_EXEC) dune build -j4

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./loquat.opam

verify: toolchain-check build
	python3 scripts/check_standards.py
	python3 scripts/check_map.py
	python3 scripts/test_checks.py
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/check_assumptions.sh

clean:
	$(OPAM_EXEC) dune clean

distclean: clean
	rm -f .lia.cache .nia.cache
