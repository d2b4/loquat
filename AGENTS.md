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

## Read in this order

1. `GOAL.md`: the cycle (plan, build, land) and "Current batch".
2. `docs/process/selecting-work.md`, "The order", with the queues at
   the head of `docs/process/backlog.md`. Together they name the next
   batch and the one plan or map row to open.
3. Before building: `docs/process/writing-workflow.md`, from
   `docs/standards/README.md` the standards its table lists for the
   kind of batch, and the headers of the files in the system's
   directory.
4. Before committing: `docs/process/review-checklist.md`.

Read these when their moment comes, and never whole:

- `docs/system-map.md`: its preamble once, then the section of the row
  at hand. It is the state of every cell.
- `docs/process/pitfalls.md`: search it for the error text when a
  tactic or tool fails, before a second attempt.
- `docs/process/reviewing.md`: when a review is due.
- `docs/process/README.md`: where each kind of record goes, what to do
  with a message from the owner, and how these guidelines change.
- `docs/vision.md` and `docs/design.md`: what the collection is for,
  and why the code is organized as it is.
- `docs/sources/ledger.md`: where a file came from; the index of one
  ledger file per system.
- `docs/experiments/`: how techniques compare. Systems may differ in
  binder representation and proof technique (`docs/vision.md`,
  "Discovery over uniformity").

`docs/process/decisions.md`, the decisions still open, is short and
read whole. Its archive is for looking up one dated entry that a
header or plan cites.

## What outranks what

Each line restates a rule that its file states in full. When two
instructions pull apart, the earlier of these wins (owner, 2026-11-20).

1. **The four commitments** of `docs/vision.md`: closed theorems,
   systems that own their statements, recorded provenance, a passing
   build. Only the owner changes them.
2. **A statement says what it proves.** A header, a citation or a map
   cell claims no more than the formal statement does. An honest
   `partial` is worth more than a `present` that overstates.
3. **The owner's decisions**, written into the rules, plans and
   backlog queues they change. For a question that a rule here sends to
   the owner, a session may follow the steps
   in Feijoa's
   [Settling a question without the owner](https://github.com/d2b4/feijoa/blob/main/docs/organization.md#settling-a-question-without-the-owner)
   instead of asking (owner, 2026-12-26). Items 2 to 6 of
   [the list above them](https://github.com/d2b4/feijoa/blob/main/docs/organization.md#what-stays-with-the-owner)
   always stay with the owner here too, and so does what this
   repository is for.
4. **The rules that `make verify` checks.**
5. **Guidelines and conventions**: file length, proof length, naming,
   layers. They yield to an adapted source and to judgment.

A rule is met in the way that changes the least. If a rule seems to
ask for the same edit in many files, or can be read two ways that
differ in how much they change, do not land the wide reading: see
`docs/process/mechanical-changes.md` (owner, 2026-11-20).

## Rules that apply everywhere

- **Imports.** A system's directory imports only the libraries pinned
  in `loquat.opam` and the systems its row in
  `docs/standards/systems-and-layers.md` allows, so that every system
  rests on the same small base. Adding a library follows
  `docs/standards/foundation-and-build.md` and is the owner's to
  approve.
- **No assumptions.** No `Axiom`, `Parameter`, `Conjecture` or
  `Admitted` in `theories/`, except an `Admitted` carrying the
  `TODO: stuck` marker, and a `Parameter Inline` inside a
  `Module Type` under `theories/LibCubical/` (owner, 2026-11-13). Every
  headline theorem
  is listed in an audit file and must print "Closed under the global
  context" (`docs/standards/proofs.md`).
- **Provenance.** Every new `.v` file needs a `(** ... *)` header and
  a row in its system's file under `docs/sources/ledger/`, which
  `python3 scripts/gen_ledger.py` writes from the header. The header
  credits its source ("Written here, following …" or "Adapted from
  …") and names its system and license
  (`docs/standards/file-layout.md`). A new source passes the license
  gate in `docs/standards/licensing.md` before its first file is
  written.
- **Verify before committing.** Run `make verify`; the review
  checklist says what it covers and what it cannot.
- **Hands off the toolchain.** Do not edit `_opam/`, `_build/` or
  `loquat.opam.locked` by hand. Change `loquat.opam`, then run
  `make setup` and `make lock`.
- **Never kill Rocq processes by pattern** (`pkill -f rocq`). Other
  repositories on the same machine compile Rocq too; stop only a
  process this session started, by its PID.
- **Others push to `main` too.** The session that monitors this
  repository pushes there on the owner's word. Never force-push, and
  fetch before judging what the last batches on `main` were.

## Commands

- Build and check: `make`, then `make verify`. If `make` fails with a
  missing `rocq`, run `make setup` first (it creates `./_opam`).
- Build one file:
  `opam exec --switch=. -- dune build theories/<path>.vo`.
- Never run `rocq compile` on a file under `theories/` or `audit/`: a
  `.vo` or `.glob` next to a source stops the dune build. Compile
  scratch copies in a temporary directory outside the repository, with
  the flags in `_CoqProject` and its `_build` path made absolute.
- Find a lemma by its type, or read a statement or a system's API: the
  `rocq-search` skill (`.claude/skills/rocq-search/SKILL.md`) runs
  Rocq's `Search`, `About` and `Locate` over every built module. Use
  it before reading `theories/` with grep, sed or cat.
- Step through proofs with coq-lsp (installed in `./_opam`) in
  preference to blind compile-edit cycles. The editor or MCP client
  must pick up `_CoqProject` from the repository root; it points
  coq-lsp at dune's compiled files in `_build/default/theories`, so
  build a changed dependency with dune before checking a file that
  imports it.
