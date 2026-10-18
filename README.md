# Loquat

Loquat is a collection of type systems, each specified in
[Rocq](https://rocq-prover.org/) and proved correct there: type safety,
normalization, decidable type checking, consistency, and, for systems
that track resources, cost or numerical error, the soundness of those
bounds. Every system follows the same layered method, so a reader can
compare how the same property is proved for different systems.

The collection works toward a dependent type theory for univalent
foundations, specified and proved in the same framework.
[`docs/vision.md`](docs/vision.md) explains the aim and the method;
[`docs/system-map.md`](docs/system-map.md) lists the systems and the
state of each property; [`docs/literature.md`](docs/literature.md)
collects the papers and developments the work draws on.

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
| `scripts/` | Setup, toolchain verification and the checks |
| `AGENTS.md` | Routing for coding agents |

## Contents

| System | Directory | Proved |
| --- | --- | --- |
| Simply typed λ-calculus with booleans | `theories/STLC/` | Type safety, determinism, normalization (Tait) |

[`docs/system-map.md`](docs/system-map.md) has the full list of planned
systems and properties; `docs/sources/ledger.md` has the provenance of
every file.

## License

MIT, see `LICENSE`. Every file states its license in its header. Code
adapted from other developments keeps their notices in
`docs/sources/licenses/`, listed in `NOTICE`; the rules are in
`docs/standards/licensing.md`.
