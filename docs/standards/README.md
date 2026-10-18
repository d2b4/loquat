# Coding standards

These rules serve the [vision](../vision.md): closed theorems, recorded
provenance, independent systems and a portable build. They deliberately
say little about technique; each system chooses its own, and the
experiments in `docs/experiments/` compare them.
`scripts/check_standards.sh` and `scripts/check_assumptions.sh` enforce
the mechanical rules; `make verify` runs both.

| Rule set | Document | Checked by script |
| --- | --- | --- |
| One prover, one namespace, one build | [foundation-and-build.md](foundation-and-build.md) | Partly (toolchain pins) |
| What goes in a file and how it starts | [file-layout.md](file-layout.md) | Yes (header, size) |
| Systems, their layers, and what each may import | [systems-and-layers.md](systems-and-layers.md) | Yes (import table) |
| Binder representations to choose from | [binders.md](binders.md) | No (guidance) |
| How proofs are written and what may be assumed | [proofs.md](proofs.md) | Yes (axioms, `Admitted`, audit) |
| How things are named | [naming.md](naming.md) | No (conventions) |
| Which licenses apply, and the gate for new sources | [licensing.md](licensing.md) | Yes (header line, notices) |

When a rule and an adapted source conflict, the rule wins inside
`theories/`; the source's form is recorded in `docs/sources/ledger.md`.
