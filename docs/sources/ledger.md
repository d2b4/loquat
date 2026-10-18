# Source ledger

This ledger records where every file in `theories/` and `audit/` came
from, with one section per system and one row per file. The Kind column
takes one of three values:

- `written`: code written here that restates the definitions and proofs
  of the work in the Follows column.
- `adapted`: code translated from another development.
- `ported`: code copied from another development with renames only.

An `adapted` or `ported` row names the upstream commit in its Follows
column, and the source's notice is kept under `licenses/`
([`../standards/licensing.md`](../standards/licensing.md)). The Lines
column is `wc -l` at the commit that added or last resized the file.

## STLC

Simply typed λ-calculus with booleans. All files written here on
2026-10-18, following the works listed.

| File | Kind | Lines | Follows |
| --- | --- | ---: | --- |
| `STLC/Syntax.v` | written | 104 | Pierce, TAPL ch. 8–9; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `STLC/Typing.v` | written | 82 | Pierce, TAPL fig. 3-1, 8-1, 9-1 |
| `STLC/Substitution.v` | written | 98 | The usual stability order, as in MetaRocq's PCUIC |
| `STLC/Safety.v` | written | 79 | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC/Determinism.v` | written | 77 | Software Foundations vol. 2, Smallstep and Norm |
| `STLC/Sigma.v` | written | 78 | σ-calculus composition laws |
| `STLC/Normalization.v` | written | 135 | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `STLC/Canonicity.v` | written | 71 | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC/Checker.v` | written | 129 | Pierce, TAPL ch. 10; bidirectional reading of Pierce and Turner, TOPLAS 2000 |

## SystemT

Gödel's System T with products and sums. All files written here on
2026-10-18, following the works listed.

| File | Kind | Lines | Follows |
| --- | --- | ---: | --- |
| `SystemT/Syntax.v` | written | 131 | Gödel 1958; Harper, PFPL ch. 9–11; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `SystemT/Typing.v` | written | 144 | Harper, PFPL ch. 9–11, statics and eager dynamics |
| `SystemT/Substitution.v` | written | 105 | The usual stability order, as in `STLC/Substitution.v` |
| `SystemT/Safety.v` | written | 132 | Harper, PFPL ch. 9; Wright and Felleisen 1994 |

## Audit

| File | Kind | Lines | Follows |
| --- | --- | ---: | --- |
| `audit/Assumptions.v` | written | 38 | — |
