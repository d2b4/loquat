# Systems and layers

**Systems are independent.** Each directory under `theories/` is one
system with its own syntax, judgments and lemmas. A system imports the
Rocq standard library, Equations, and its own files. It imports another
system only when the table below declares it an extension of that
system. The dependent ladder (D1 to D5 in the system map) is expected to
reuse earlier rungs this way.

**Variants are systems.** A second version of a system, proved with a
different technique, is its own directory named after the original with
a suffix for the technique (`STLC_LN` for locally nameless, `STLC_NbE`
for normalization by evaluation), with its own row below and in the
system map.

**Layers are descriptive.** The stages in [`../vision.md`](../vision.md)
(specification, syntactic metatheory, semantic metatheory, algorithms)
help a reader find where a proof sits; a system may organize its files
differently. A file header names its stage in the optional `Layer:`
field ([file-layout.md](file-layout.md)).

## Import table

`scripts/check_standards.sh` holds its own copy of this table, in
`SYSTEM_IMPORTS`, and fails on a directory with no row there. Change the
two together.

| System | May also import |
| --- | --- |
| `STLC` | nothing |
| `SystemT` | nothing |
| `STLC_Intrinsic` | nothing |
| `STLC_Scoped` | nothing |
| `STLC_NbE` | nothing |
| `SystemF` | nothing |
| `Linear` | nothing |
| `Graded` | nothing |
| `Fuzz` | nothing |
| `Cost` | nothing |
| `AARA` | nothing |
| `Session` | nothing |
| `MLTT` | nothing |
| `MLTTSigmaId` | `MLTT`, for its files that do not depend on the terms: `Utils`, `Tactics`, `PackedPER`, the PER tactics, `AutoSubst/core`, `AutoSubst/unscoped` and `Syntax/BasicAst` |
| `MLTTUniverses` | `MLTT`, for the same files as `MLTTSigmaId` except `Syntax/BasicAst` |
| `MLTTUnivalence` | `MLTTUniverses` |
| `MLTTTarget` | `MLTT`, for the same files as `MLTTUniverses` |
| `MLTTSigmaId_WeakJ` | `MLTT`, for the same files as `MLTTSigmaId` |

`MLTTSigmaId` is D2, the second rung of the ladder. Its terms have
constructors that D1's lack, so every file that mentions terms is
restated in it; it imports from `MLTT` only the files that do not.
`MLTTUniverses` is D3, the third rung, built from D2's files in the
same way. `MLTTUnivalence` is D4, the fourth rung. Its terms
and judgments are D3's, so it imports `MLTTUniverses` whole and adds
only the axioms it assumes in the context. `MLTTTarget` is D5, the
target. Its terms add unit, booleans and sums to D3's, so it is built
from D3's files as D3 was built from D2's. `MLTTSigmaId_WeakJ` is
D2-W, the variant of D2 with weak J. Its terms add J's propositional
computation rule to D2's, so it is built from D2's files in the same
way.

**Why:** a shared syntax library would make every system pay for the
binders of the richest one, and a change to it could break systems that
do not need the change. Restating renaming and substitution in each
system costs less: in STLC it takes about 150 lines, the operations in
`Syntax.v` and the laws in `Sigma.v` (counted with `wc -l` on
2026-10-18). Restating them also lets binders be compared across
systems.
