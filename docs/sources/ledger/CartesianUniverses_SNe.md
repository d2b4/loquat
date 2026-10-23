# Source ledger: CartesianUniverses_SNe

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianUniverses_SNe

C4-SNe, the variant that runs the experiment "Injectivity under a
cubical universe" of map section 7: C1b-SNe's fragment (booleans and
path types, without Kan composition or cofibrations) with one Tarski
universe of codes for booleans and path types, over C4's syntax and its
laws. Written here, following C1b-SNe and C4, whose rules follow
Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, "Syntax
and models of Cartesian cubical type theory" (MSCS 31, 2021, published
version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianUniverses_SNe/Typing.v` | written | The rules of C1b-SNe's `Typing.v`, and those of C4's `Typing.v` for one universe with codes of booleans and path types; Angiuli et al., MSCS 2021, §2.10, §2.12, §2.13 [1] |
| `CartesianUniverses_SNe/Stability.v` | written | C1b-SNe's `Stability.v`, with C4's cases of the universe; Angiuli et al., MSCS 2021, §2.3, §2.6 |
| `CartesianUniverses_SNe/Examples.v` | written | The rules of `Typing.v`; Angiuli et al., MSCS 2021, §2.10, §2.12 |

1. One universe `TU 0`, with no composition, so no Glue types; no code
   of a universe and no lifts; as in C1b-SNe, `if` is non-dependent
   and judgments have no context of cofibrations.
