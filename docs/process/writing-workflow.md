# Writing workflow

These steps add a system, or one property of an existing system.

1. **Read the source.** For a textbook result, read the statement and
   the proof sketch. For an adapted development, read the files at a
   pinned commit, from a read-only checkout outside the repository, and
   record the commit in the system's ledger file under
   `docs/sources/ledger/`.
2. **Write the header first.** Create `theories/<System>/<File>.v` with
   the header docstring that `docs/standards/file-layout.md` describes,
   and add its row to the system's file under `docs/sources/ledger/`
   (a new system gets a new file, listed in `docs/sources/ledger.md`).
   dune finds the file without a listing.
3. **Specification before metatheory.** For a new system, write syntax,
   typing and reduction or equality, with an `Example` for each
   judgment, and compile before stating any theorem.
4. **State before proving.** Write each theorem with a temporary
   `Proof. Admitted.` and a `(* TODO: stuck *)` marker, compile, and fix
   the statement until it says what the map's property says.
5. **Search before writing a helper.** Before stating a helper lemma,
   search for its statement with `Search` (through coq-lsp's query, or
   `rocq_query`), in `LibLogRel` first, then the system's own files and
   the libraries its row imports; use what is found instead of
   restating it (owner request of 2026-10-20).
6. **Prove**, choosing the binder representation and proof techniques
   that suit the system (`docs/standards/binders.md` lists the binder
   options). Step through proofs with coq-lsp.
7. **Audit.** Add each headline theorem to its audit file: `audit/Assumptions.v`
   for sections 1 to 5 of the map, `audit/Dependent.v` for section 6,
   `audit/DependentDec.v` for section 6's algorithms, and
   `audit/Cubical.v` for section 7. A cell that becomes `present` gets
   a line in `audit/cells.txt` naming its audit entries.
8. **For a variant**, update or write its experiment note in
   `docs/experiments/` when the variant reaches the properties of the
   system it is compared with.
9. **Run `make verify`**, then the review checklist. Commit the files,
   the ledger rows, the audit lines and the updated map cells in one
   commit whose message carries the plan, with "Current batch" in
   `GOAL.md` cleared to `(none)`.

If a proof stalls after several attempts, commit it as a stub, so the
next session starts from the stuck point: keep its `Admitted` with the
marker and what was tried, add a line to [backlog.md](backlog.md), and
leave the theorem out of the audit
([`../standards/proofs.md`](../standards/proofs.md)).

A trap met on the way, in a tactic, a tool or a model's definitions,
gets a dated line in [pitfalls.md](pitfalls.md), extending the entry that
a search for its tactic and error message finds; a defect in a script
or tool gets one in [backlog.md](backlog.md).
