# Loquat

Loquat is a collection of type systems specified in
[Rocq](https://rocq-prover.org/), each with mechanized proofs of its
metatheory: type safety, normalization, consistency, decidable type
checking and, for systems that bound resources, cost or numerical error,
the soundness of the bound. Its aim is a dependent type theory for
univalent foundations, proved under the same rules as the smaller
systems. The smaller systems come first, so that proof techniques can be
compared on them before the target uses them.

Nearly all of these results, and many of their mechanizations, are the
work of others. Each file's header names the work it follows, and
[`docs/literature.md`](docs/literature.md) collects the papers and
developments.

To read further:

- [`docs/vision.md`](docs/vision.md): the aim, the rules every system
  shares, and the target theory.
- [`docs/system-map.md`](docs/system-map.md): the systems and the state
  of each property.
- [`docs/experiments/`](docs/experiments/): comparisons of techniques
  across variants of a system.

## Build

```bash
make setup     # one-time: create ./_opam and install the pinned toolchain
make           # compile theories/ (parallel: make -j)
make verify    # toolchain pins + full build + standards and assumption checks
```

`make setup` needs `opam`, `git` and `make` on the PATH and builds
OCaml, Rocq, the Rocq standard library and Equations from source, which
takes tens of minutes the first time. The exact versions are in
`loquat.opam`.

## Layout

| Path | What it holds |
| --- | --- |
| `theories/` | The systems, namespace `Loquat`, one directory per system |
| `audit/` | The headline theorems of each system, checked for axioms |
| `docs/standards/` | Rules the code must satisfy |
| `docs/process/` | How work is chosen, written, reviewed and recorded |
| `docs/sources/` | Where each file's ideas or code came from |
| `docs/experiments/` | Comparisons of techniques across variants of a system |
| `scripts/` | Setup, toolchain verification and the checks |
| `AGENTS.md` | Routing for coding agents |

## Contents

On 2026-10-18 the collection holds two systems: the simply typed
λ-calculus with booleans (`theories/STLC/`) and System T with products
and sums (`theories/SystemT/`). The
[system map](docs/system-map.md) is kept current: it records what is
proved about each system and which systems are planned.
`docs/sources/ledger.md` indexes the provenance of every file, kept in
one file per system under `docs/sources/ledger/`.

## License

MIT, see `LICENSE`. Every file states its license in its header. Code
adapted from other developments keeps their notices in
`docs/sources/licenses/`, listed in `NOTICE`; the rules are in
`docs/standards/licensing.md`.
