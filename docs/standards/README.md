# Coding standards

These rules carry out the four commitments of the
[vision](../vision.md#commitments): closed theorems, systems that own
their statements, recorded provenance and a passing build. They say
little about technique, because each system chooses its own and the
experiments in `docs/experiments/` compare them.

Read the standards a batch touches, not all of them. `make verify`
enforces the mechanical rules, so the prose matters most where the
last column says a script checks only part.

| Rule set | Document | Read when | Checked by script |
| --- | --- | --- | --- |
| One prover, one namespace, one build | [foundation-and-build.md](foundation-and-build.md) | Building, or adding a dependency | Partly (toolchain pins) |
| What goes in a file and how it starts | [file-layout.md](file-layout.md) | Creating a file or editing a header | Partly (header fields, size, whitespace, ledger rows) |
| Systems, libraries and translations; what each may import; no copies | [systems-and-layers.md](systems-and-layers.md) | Creating a file, a system or a library lemma; changing an import | Partly (import table, duplicate names and files) |
| What each directory holds | [directories.md](directories.md) | Working in a directory for the first time | No (reference) |
| Binder representations to choose from | [binders.md](binders.md) | Starting a system's syntax | No (guidance) |
| How proofs are written and what may be assumed | [proofs.md](proofs.md) | Every batch that proves | Partly (axioms, `Admitted`, `Defined` comments, audit) |
| How things are named | [naming.md](naming.md) | Naming a directory, file, judgment or theorem | No (conventions) |
| Which licenses apply, and the gate for new sources | [licensing.md](licensing.md) | Citing or adapting a source | Partly (header line, notice files) |

`scripts/check_standards.py` and `scripts/check_assumptions.sh` check
the mechanical rules, and `make verify` runs both, with
`scripts/check_map.py`, which checks the system map's notes, cells
and the library paths of its features table,
and `scripts/test_checks.py`, which runs the two Python checks, and
`scripts/importers.py` and `scripts/library_refs.py` (the reference
counts of each library, from dune's `.glob` files), on the fixtures of
`scripts/check-fixtures/`:
a change to a rule changes a fixture's `expected.txt` with it.

When a rule and an adapted source conflict, the rule wins inside
`theories/`, and the file's header, whose `Source:` paragraph the
ledger (`docs/sources/ledger.md`) repeats, records how the source
differed. Conventions
and guidance yield to the source instead: an adapted file keeps the
source's names and binders.
