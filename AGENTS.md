# AGENTS.md

Guidance for coding agents working in Loquat. `CLAUDE.md` is a symlink
to this file.

## What this is

A collection of type systems, each specified in Rocq with mechanized
proofs of its metatheory. The code is `theories/` (namespace `Loquat`),
one directory per system. The rules it must satisfy are in
`docs/standards/`; the way work is chosen and recorded is in
`docs/process/`; the origin of every file is in `docs/sources/`.

## Start here

- To know what the collection is for and what to do next:
  `docs/vision.md`, then `docs/system-map.md`. Choose work by finding a
  gap in the map, following `docs/process/selecting-work.md`.
- To build or check: `make`, then `make verify`. If `make` fails with a
  missing `rocq`, run `make setup` first (it creates `./_opam`).
- To add a system or a proof: read `docs/standards/README.md` (the
  rules) and `docs/process/writing-workflow.md` (the steps), then the
  file headers in the system's directory.
- To find where a file came from: `docs/sources/ledger.md`.
- To compare techniques: `docs/experiments/`. Systems may use different
  binder representations and proof techniques; only the rules below are
  shared.
- To compile one file:
  `opam exec --switch=. -- rocq compile -Q theories Loquat theories/<path>.v`

## Rules that apply everywhere

- A system's directory imports only the libraries pinned in
  `loquat.opam` (today `Stdlib` and `Equations`) and the systems its row
  in `docs/standards/systems-and-layers.md` allows. Adding a library
  follows `docs/standards/foundation-and-build.md`.
- No `Axiom`, `Parameter` or `Admitted` in `theories/` except an
  `Admitted` carrying the `TODO: stuck` marker. Every headline theorem
  is listed in `audit/Assumptions.v` and must be closed under the global
  context; `make verify` checks this.
- Every new `.v` file needs a `(** ... *)` header with its source,
  system, dependencies and a `License:` line, an entry in `_CoqProject`, and a
  row in `docs/sources/ledger.md`. A new source passes the license gate
  in `docs/standards/licensing.md` before its first file is written.
- Run `make verify` before handoff. It runs the toolchain pin check, the
  full build, `scripts/check_standards.sh` and
  `scripts/check_assumptions.sh`.
- Do not edit `_opam/`, `Makefile.rocq`, or the lock file by hand.
  Change `loquat.opam`, then run `make setup` and `make lock`.
- Never kill Rocq processes by pattern (`pkill -f rocq`). Other
  repositories on the same machine compile Rocq too; stop only a
  process this session started, by its PID.

## Interactive proving

Prefer stepping through proofs with coq-lsp (installed in `./_opam`)
over blind compile-edit cycles. The editor or MCP client must pick up
`_CoqProject` from the repository root.
