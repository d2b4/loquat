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

# -j8: eight workers of 300-440 MB fit the 6G memory cap; the
# out-of-memory kills of 2026-10-19 and 20 were 20-job builds and hung
# proofs (owner decision of 2026-10-21). Workers have since grown to
# about 1.5 GB, and several together can fill a session's cap, so a
# failed eight-job build runs again with three jobs; dune keeps what the
# first attempt built, so a real error fails the second time quickly
# (owner request of 2026-11-16).
build:
	$(OPAM_EXEC) dune build -j8 || $(OPAM_EXEC) dune build -j3

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./loquat.opam

verify: toolchain-check build
	python3 scripts/check_standards.py
	python3 scripts/gen_ledger.py --check
	python3 scripts/check_map.py
	python3 scripts/test_checks.py
	uv run -q --project .claude/skills/rocq-search python -m unittest discover -q -s .claude/skills/rocq-search
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/check_assumptions.sh

clean:
	$(OPAM_EXEC) dune clean

distclean: clean
	rm -f .lia.cache .nia.cache
