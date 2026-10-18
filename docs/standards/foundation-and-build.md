# Foundation and build

**One prover.** Rocq 9.1 with its standard library and Equations, at the
versions pinned in `loquat.opam`. Proofs are in ordinary Rocq: `Prop`
for judgments, `Type` for syntax. The metalanguage is deliberately
weaker in assumptions than many object theories studied here; no
library of axioms is loaded.

**One namespace.** The logical root is `Loquat`, mapped from `theories/`
by the `-Q theories Loquat` line in `_CoqProject`. A file at
`theories/A/B.v` is `Loquat.A.B`. The only other line is
`-Q audit Loquat.Audit`, for the assumption audit.

**One build.** `rocq makefile` generates `Makefile.rocq` from
`_CoqProject`; the top-level `Makefile` wraps it and the scripts. Every
`.v` file under `theories/` and `audit/` is listed in `_CoqProject`, so
editors, coq-lsp and the build agree on the file set.

**New dependencies** (Flocq for floating point, Autosubst for binders, a
ported development's support library) are added to `loquat.opam` with
an exact version, to the pin list in `scripts/verify_toolchain.sh`, and
to the license table in [licensing.md](licensing.md), in one commit.
