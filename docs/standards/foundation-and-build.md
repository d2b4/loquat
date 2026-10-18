# Foundation and build

**One prover.** Rocq 9.1 with its standard library and Equations, at the
versions pinned in `loquat.opam`. Proofs are in ordinary Rocq: `Prop`
for judgments, `Type` for syntax. No axioms are loaded, so the
metalanguage assumes less than some of the object theories studied
here, such as D4 with univalence.

**One namespace.** The logical root is `Loquat`, mapped from `theories/`
by the `-Q theories Loquat` line in `_CoqProject`. A file at
`theories/A/B.v` is `Loquat.A.B`. The only other line is
`-Q audit Loquat.Audit`, for the assumption audit.

**One build.** `rocq makefile` generates `Makefile.rocq` from
`_CoqProject`; the top-level `Makefile` wraps it and the scripts. Every
`.v` file under `theories/` and `audit/` is listed in `_CoqProject`, so
editors, coq-lsp and the build agree on the file set.

**A new dependency** goes into `loquat.opam` with an exact version,
into the pin list in `scripts/verify_toolchain.sh`, and into the
license table in [licensing.md](licensing.md), all in one commit.
Likely candidates are Flocq for floating point, Autosubst for binders,
and the support library of a development being adapted.
