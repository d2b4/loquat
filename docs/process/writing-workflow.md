# Writing workflow

These steps add a system, or one property of an existing system. Each
names the standard that holds its rule; read that standard's section
when the step comes up.

1. **Read the source.** For a textbook result, read the statement and
   the proof sketch. For an adapted development, read the files at a
   pinned commit, from a read-only checkout outside the repository, and
   record the commit in each file's header, and the source's license
   and notice in the preamble of its section under
   `docs/sources/ledger/`. A new source passes the license gate first
   (`../standards/licensing.md`).
2. **Name where it lives.** Before creating a file, name where its
   lemmas should live: in a library (`LibLogRel` for section 6,
   `LibCubical` or C1a's `CartesianInterval` for section 7, `LibRen`,
   `LibSteps`, `LibGrades` or `LibCert` elsewhere), when their statement
   holds for more than one system or a sibling already states it; or in
   the system's own directory, saying why (the feature is the system's
   alone, or its statement differs). The map's "Features and their
   libraries" says where each feature is held today. The plan in
   `GOAL.md` names the choice, because a file that starts in the wrong
   place is moved later at the cost of a refactoring batch (owner,
   2026-11-16). A plan for a new system starts from its features
   (owner, 2026-11-16): it lists the system's features,
   the library file that holds each, and the assembly files it will
   write (`../standards/systems-and-layers.md`, "A system is features
   plus an assembly"), and reports the lines it imports against the
   lines it writes, as a ratio that gates nothing.
3. **Write the header first.** Create `theories/<System>/<File>.v` with
   the header docstring that `../standards/file-layout.md` describes,
   and run `python3 scripts/gen_ledger.py`, which writes its row under
   `docs/sources/ledger/` from the header (a new system first gets a
   section there, as `docs/sources/ledger.md` says).
   dune finds the file without a listing.
4. **Specification before metatheory.** For a new system, write syntax,
   typing and reduction or equality, with an `Example` for each
   judgment, and compile before stating any theorem.
5. **State before proving.** Write each theorem with a temporary
   `Proof. Admitted.` and a `(* TODO: stuck *)` marker, compile, and fix
   the statement until it says what the map's property says.
6. **Search before writing a helper.** Before stating a helper lemma,
   search for its statement with `Search` (the `rocq-search` skill, or
   `rocq_query`), in the shared libraries first (`LibLogRel` and
   `LibCubical`; owner, 2026-11-16), then the system's own files and
   the other libraries its row imports. Use what is found instead of
   restating it: a restated lemma is a coherence defect that a later
   batch pays for (owner, 2026-10-20). A lemma that generalizes one
   already proved, such as a congruence at more arguments, replaces
   the special case's proof: the special case becomes a one-line
   corollary or goes (review of section 7, 2026-11-21).
7. **Prove**, choosing the binder representation and proof techniques
   that suit the system (`../standards/binders.md` lists the binder
   options). Step through proofs with coq-lsp
   (`../standards/proofs.md`).
8. **Audit.** Add each headline theorem to the audit file of its map
   section (`../standards/proofs.md`, "Closed headline theorems",
   lists them). A cell that becomes `present` gets a line in
   `audit/cells.txt` naming its audit entries.
9. **For a variant**, update or write its experiment note in
   `docs/experiments/` when the variant reaches the properties of the
   system it is compared with.
10. **Run `make verify`**, then the [review checklist](review-checklist.md).
    Commit the files, the ledger rows, the audit lines and the updated
    map cells in one commit whose message carries the plan, with
    "Current batch" in `GOAL.md` cleared to `(none)`.

## When a step fails

**A tactic or a tool fails with an error you have not just caused.**
Search [pitfalls.md](pitfalls.md) for the error's most distinctive
words before a second attempt:
`grep -n -i '<words>' docs/process/pitfalls.md | cut -c1-300`. Its
head says how the file is laid out. The file exists so that a trap is
paid for once.

**A trap is new.** Add it to [pitfalls.md](pitfalls.md) as its head
describes, extending the entry that a search for its tactic and error
message finds. A defect in a script or tool gets a dated line in
[backlog.md](backlog.md) instead, because it is work to do.

**A proof stalls after several attempts.** Commit it as a stub, so the
next session starts from the stuck point: keep its `Admitted` with the
marker and what was tried, add a line to the backlog, and leave the
theorem out of the audit (`../standards/proofs.md`).

**The change would touch many files in the same way.** See
[mechanical-changes.md](mechanical-changes.md) for what is decided.
