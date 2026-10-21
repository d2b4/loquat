# Loquat

Loquat is a collection of type systems specified in
[Rocq](https://rocq-prover.org/), each with proofs of its metatheory:
type safety, normalization, consistency, decidable type checking and,
for systems that bound cost or numerical error, the soundness of the
bound. The systems include simply typed and polymorphic λ-calculi,
substructural and graded systems, cost analyses, session types, a
ladder of dependent type theories and a cubical branch. The ladder ends
at a type theory for univalent foundations, which
[`docs/vision.md`](docs/vision.md) describes.
[`docs/system-map.md`](docs/system-map.md) lists each system, the state
of each property, and the systems planned.

Nearly every result is already known on paper, and most have been
mechanized before. Some files are adapted from
[LogRel-Coq](https://github.com/CoqHott/logrel-coq), and the others
were written for Loquat. Each file's header says which, and names the
work it follows. The source ledger lists every file with its source,
and the upstream commit of any adapted code;
[`docs/sources/ledger.md`](docs/sources/ledger.md) is its index, and
[`docs/literature.md`](docs/literature.md) collects the papers and
developments. Some systems have variants that prove the same properties
another way, and [`docs/experiments/`](docs/experiments/) compares them.

## Build

```bash
make setup     # once: create ./_opam and build the pinned toolchain
make           # compile theories/ with dune
make verify    # check the toolchain pins, build, and run the standards, map and assumption checks
```

`make setup` needs `opam`, `git` and `make`. The first run takes tens of
minutes, because it builds OCaml, Rocq, the Rocq standard library and
Equations from source. The versions are pinned in `loquat.opam` and
`loquat.opam.locked`. `make verify` also needs `python3`, for its
standards and map checks.

## Rules

The rules every file follows are in [`docs/standards/`](docs/standards/)
and in the commitments in `docs/vision.md`. Among them:

- Files import only the Rocq standard library, Rocq's Ltac2, Equations,
  and the Loquat directories their system may use. No axioms are
  loaded.
- Every headline theorem is listed in a file under `audit/`, and
  `make verify` fails if any of them depends on an axiom. A theorem
  that needs an assumption takes it as a hypothesis.
- Each system owns its syntax, judgments and headline theorems. It may
  share code through a library or by extending another system, or
  restate everything it uses (`docs/standards/systems-and-layers.md`).

## How the collection is developed

Most commits are made by unattended coding-agent sessions. Each session
reads [`GOAL.md`](GOAL.md), takes the first gap in the system map that
it can start, builds it, and commits it once `make verify` passes.
[`docs/process/`](docs/process/) describes how a session chooses,
writes, checks and records its work.

## License

Every file is under the MIT license in [`LICENSE`](LICENSE) and says so
in its header. LogRel-Coq is also MIT; the files adapted from it keep
its notice, which is in `docs/sources/licenses/` and listed in
[`NOTICE`](NOTICE). The licensing rules are in
`docs/standards/licensing.md`.
