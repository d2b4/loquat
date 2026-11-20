# Foundation and build

**One prover.** Rocq 9.1 with its standard library and Equations, at the
versions pinned in `loquat.opam`. Proofs are in ordinary Rocq: `Prop`
for judgments, `Type` for syntax. No axioms are loaded, so the
metalanguage assumes less than some of the object theories studied
here, such as D4 with univalence.

**One namespace.** The logical root is `Loquat`, the theory that
`theories/dune` declares over `theories/` and its subdirectories
(`include_subdirs qualified`). A file at `theories/A/B.v` is
`Loquat.A.B`. The audit files under `audit/` are `Loquat.Audit`.

**One build.** dune builds every `.v` file under `theories/`
(`dune-project`, `theories/dune`), rebuilding only what changed and
dropping the output of a deleted file; the top-level `Makefile` wraps it
and the scripts. Build one file with
`opam exec --switch=. -- dune build theories/<Dir>/<File>.vo`. The audit
files are loaded against dune's output by rules in `audit/dune`, which
`scripts/check_assumptions.sh` builds and a plain `dune build` skips;
dune reruns a load only when its audit file or a compiled theory
changed, so `make verify` on an unchanged tree reads cached results. `_CoqProject` lists no files: its two lines point coq-lsp and
other editors at `_build/default/theories` and at `audit/`. Compile
scratch or truncated copies in a temporary directory outside the
repository, with those flags and the `_build` path made absolute, never
with `rocq compile` on a file under `theories/` or `audit/`, since dune
refuses to build while a `.vo` or `.glob` sits beside a source.

**No build runs only to be timed** (owner, 2026-11-13). Clean builds
take too long to spend on a measurement. A batch may note a build time it sees in a
build it runs anyway.

**A new dependency** is the owner's to approve (owner, 2026-11-16). It goes into
`loquat.opam` with an exact version, into the pin list in `scripts/verify_toolchain.sh`, and into the
license table in [licensing.md](licensing.md), all in one commit.
Likely candidates are Flocq for floating point, Autosubst for binders,
and the support library of a development being adapted.
