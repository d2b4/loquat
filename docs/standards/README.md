# Coding standards

These rules carry out the four commitments of the
[vision](../vision.md#commitments): closed theorems, systems that own
their statements, recorded provenance and a passing build. They say
little about technique, because each system chooses its own and the
experiments in
`docs/experiments/` compare them. `scripts/check_standards.py` and
`scripts/check_assumptions.sh` check the mechanical rules, and
`make verify` runs both, with `scripts/check_map.py`, which checks the
system map's notes and cells, and `scripts/test_checks.py`, which runs
the two Python checks on the fixtures of `scripts/check-fixtures/`: a
change to a rule changes a fixture's `expected.txt` with it.

| Rule set | Document | Checked by script |
| --- | --- | --- |
| One prover, one namespace, one build | [foundation-and-build.md](foundation-and-build.md) | Partly (toolchain pins) |
| What goes in a file and how it starts | [file-layout.md](file-layout.md) | Partly (header fields, size, whitespace, ledger rows) |
| Systems, variants, libraries and translations, and what each may import | [systems-and-layers.md](systems-and-layers.md) | Partly (import table, duplicate names and files) |
| Binder representations to choose from | [binders.md](binders.md) | No (guidance) |
| How proofs are written and what may be assumed | [proofs.md](proofs.md) | Partly (axioms, `Admitted`, `Defined` comments, audit) |
| How things are named | [naming.md](naming.md) | No (conventions) |
| Which licenses apply, and the gate for new sources | [licensing.md](licensing.md) | Partly (header line, notice files) |

When a rule and an adapted source conflict, the rule wins inside
`theories/`, and the ledger row (in `docs/sources/ledger/`, indexed by
`docs/sources/ledger.md`) records how
the source differed. Conventions and guidance yield to the source
instead: an adapted file keeps the source's names and binders.
