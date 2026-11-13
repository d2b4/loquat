# AGENTS.md

Guidance for coding agents working in Loquat. `CLAUDE.md` is a symlink
to this file.

## What this is

Loquat is a collection of type systems, each specified in Rocq with
mechanized proofs of its metatheory. Most of the results are published
work by others, and each file's header credits the work it follows.

- `theories/` holds the code, namespace `Loquat`, one directory per
  system.
- `docs/standards/` holds the rules the code must satisfy.
- `docs/process/` says how work is chosen, written and recorded.
- `docs/sources/` records where every file came from.

## Start here

- To know what the collection is for and what to do next:
  `docs/vision.md`, then `docs/system-map.md`. Choose work by finding a
  gap in the map, following `docs/process/selecting-work.md`.
- To know how the code is organized, how systems share it and why
  (the product line, its problems, the decisions, their history and
  their grounding in the literature): `docs/design.md`.
- To build or check: `make`, then `make verify`. If `make` fails with a
  missing `rocq`, run `make setup` first (it creates `./_opam`).
- To learn a system's API or a lemma's statement, or to find a lemma by
  its type: the `rocq-search` skill (`.claude/skills/rocq-search/SKILL.md`)
  runs Rocq's `Search`, `About` and `Locate` over every built module. Use
  it before reading `theories/` with grep, sed or cat.
- To add a system or a proof: read `docs/standards/README.md` (the
  rules) and `docs/process/writing-workflow.md` (the steps), then the
  file headers in the system's directory.
- To find where a file came from: `docs/sources/ledger.md`, the index
  of one ledger file per system under `docs/sources/ledger/`.
- To compare techniques: `docs/experiments/`. Systems may differ in
  binder representation and proof technique (`docs/vision.md`,
  "Discovery over uniformity").
- To build one file:
  `opam exec --switch=. -- dune build theories/<path>.vo`. Never run
  `rocq compile` on a file under `theories/` or `audit/`: a `.vo` or
  `.glob` next to a source stops the dune build. Compile scratch copies
  in a temporary directory outside the repository, with the flags in
  `_CoqProject` and its `_build` path made absolute.

## Rules that apply everywhere

- A system's directory imports only the libraries pinned in
  `loquat.opam` (on 2026-10-18, `Stdlib` and `Equations`) and the
  systems its row in `docs/standards/systems-and-layers.md` allows. Adding a library
  follows `docs/standards/foundation-and-build.md`.
- No `Axiom`, `Parameter`, `Conjecture` or `Admitted` in `theories/`,
  except an `Admitted` carrying the `TODO: stuck` marker, and a
  `Parameter Inline` inside a `Module Type` under `theories/LibCubical/`
  (owner decision of 2026-11-13, `docs/standards/proofs.md`). Every
  headline theorem is listed in an audit file (`audit/Assumptions.v`,
  or `audit/Dependent.v` and `audit/DependentDec.v` for the dependent
  ladder, or `audit/Cubical.v` for the cubical branch) and must depend
  on no axioms (`Print Assumptions` reports "Closed under the global
  context"); `make verify` checks this.
- Every new `.v` file needs a `(** ... *)` header and a row in
  its system's file under `docs/sources/ledger/`; dune builds every `.v` file under
  `theories/`, so it needs no list entry. The header
  credits its source ("Written here, following …" or "Adapted from …")
  and names its system and license
  (`docs/standards/file-layout.md`). A new source passes the license
  gate in `docs/standards/licensing.md` before its first file is
  written.
- Run `make verify` before committing. It runs the toolchain pin check,
  the full build, `scripts/check_standards.py`, `scripts/check_map.py`
  and `scripts/check_assumptions.sh`.
- Do not edit `_opam/`, `_build/` or `loquat.opam.locked` by
  hand. Change `loquat.opam`, then run `make setup` and `make lock`.
- Never kill Rocq processes by pattern (`pkill -f rocq`). Other
  repositories on the same machine compile Rocq too; stop only a
  process this session started, by its PID.

## Interactive proving

Prefer stepping through proofs with coq-lsp (installed in `./_opam`)
over blind compile-edit cycles. The editor or MCP client must pick up
`_CoqProject` from the repository root; it points coq-lsp at dune's
compiled files in `_build/default/theories`, so build a changed
dependency with dune before checking a file that imports it.
