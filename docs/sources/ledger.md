# Source ledger

Where every file in `theories/` and `audit/` came from. One section per
system; one row per file. Kind: `original` (written here, possibly
following a published proof), `adapted` (code translated from another
development, which then has an upstream commit and a notice), or
`ported` (code copied with renames only). Lines are `wc -l` at the
commit that added or last resized the file.

## STLC

Simply typed λ-calculus with booleans. All files original, written
2026-10-18.

| File | Kind | Lines | Follows |
| --- | --- | ---: | --- |
| `STLC/Syntax.v` | original | 103 | Pierce, TAPL ch. 8–9; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `STLC/Typing.v` | original | 82 | Pierce, TAPL fig. 8-1, 8-2, 9-1 |
| `STLC/Substitution.v` | original | 97 | Stability order of MetaRocq's PCUIC |
| `STLC/Safety.v` | original | 78 | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC/Determinism.v` | original | 77 | Software Foundations vol. 2, Smallstep and Norm |
| `STLC/Sigma.v` | original | 77 | σ-calculus composition laws |
| `STLC/Normalization.v` | original | 134 | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `STLC/Canonicity.v` | original | 72 | Martin-Löf 1975 canonicity, in the form of Pierce, TAPL ch. 12 |
| `STLC/Checker.v` | original | 127 | Bidirectional synthesis, Pierce and Turner, TOPLAS 2000 |

## Audit

| File | Kind | Lines | Follows |
| --- | --- | ---: | --- |
| `audit/Assumptions.v` | original | 29 | — |
