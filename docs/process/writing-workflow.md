# Writing workflow

For one system, or one property of an existing system.

1. **Read the source.** For a textbook result, the statement and proof
   sketch. For an adapted development, the files at a pinned commit,
   from a read-only checkout outside the repository; record the commit
   in the ledger.
2. **Write the header first.** Create `theories/<System>/<File>.v` with
   the docstring of `docs/standards/file-layout.md`, add it to
   `_CoqProject`, and add its ledger row.
3. **Specification before metatheory.** For a new system, write syntax,
   typing and reduction or equality, with an `Example` for each
   judgment, and compile before stating any theorem.
4. **State before proving.** Write each theorem with `Proof. Admitted.`
   and a `(* TODO: stuck *)` marker, compile, and fix the statement
   until it says what the map's property says.
5. **Prove**, choosing the binder representation and proof techniques
   that suit the system (`docs/standards/binders.md` lists the binder
   options). Step through proofs with coq-lsp.
6. **Audit.** Add each headline theorem to `audit/Assumptions.v`.
7. **For a variant**, update or write its experiment note in
   `docs/experiments/` when the variant reaches the properties of the
   system it is compared with.
8. **Run `make verify`**, then the review checklist, then commit the
   files, `_CoqProject`, the ledger rows, the audit lines and the map's
   state change together.

If a proof stalls after several attempts, keep its `Admitted` with the
marker, add a line to [backlog.md](backlog.md) naming what was tried,
leave the theorem out of the audit, and commit, so the next session
starts from the stuck point.
