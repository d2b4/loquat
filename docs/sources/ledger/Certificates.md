# Source ledger: Certificates

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## LibCert

The certificates of the system map's columns: a `Decider` for Dec,
written here for the owner's request of 2026-10-22, and the records
`Consistent`, `NonDegenerate` and `Canonical` for Cons and
`Normalizing` for Norm, written here for the owner's request of
2026-11-16 (`docs/process/decisions.md`).
No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibCert/Decider.v` | written | The Stdlib's `reflect` (`Bool`), for a boolean decision procedure |
| `LibCert/TypeDeciders.v` | written | The decision procedures of D1's `Checker/Decidability.v` and `Checker/ConvDecisionClosed.v`, in the shape of the one procedure, `check` for typing, of LogRel-Coq's `theories/Decidability.v` at `9ca549d` |
| `LibCert/PropDeciders.v` | written | `LibCert/TypeDeciders.v`, for judgments in Prop over separate sorts of types and terms, as in the cubical rows, and on given domains, as C2's |
| `LibCert/Consistency.v` | written | `LibCert/Decider.v`, for the Cons column: the records `Consistent`, `NonDegenerate` and `Canonical` over a system's judgments of closed terms, its types and terms of one sort or two, and a toy instance of each |
| `LibCert/Normalizing.v` | written | `LibCert/Consistency.v`, for the Norm column: the record `Normalizing` over a system's typing judgment in a context, a relation and a predicate of normal forms, and a toy instance |

## Certificates

One certificate for each `present` cell of the columns `LibCert`
covers, built from the cell's own theorems. Written here. No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Certificates/DecNonDependent.v` | written | The `check_correct` theorem of each system of map sections 1 to 5 |
| `Certificates/ConsNonDependent.v` | written | The theorem of the Cons cell of each system of map sections 1 to 5 |
| `Certificates/ConsDependent.v` | written | The `Consistency.v` and `Canonicity.v` of D1, D2 and D3, and D2-W's consistency through its translation into D2 |
| `Certificates/ConsCubical.v` | written | The `Consistency.v` and `Canonicity.v` of C1b, C1b-SNe, C1c, C2, C2-Plain, C3, C4, C4-SNe and C5 (C5's `Consistency.v` and `ConsistencyEmpty.v`) |
| `Certificates/NormNonDependent.v` | written | The theorem of the Norm cell of each system of map sections 1 to 5 |
| `Certificates/NormDependent.v` | written | The weak-head normalisation in `Normalisation.v` of D1, D2, D2-W, D3 and D5, D4's contexts, D5-Sig's `Signature/Normalisation.v`, and D5-Lvl's `Levels/LevelNormalisation.v` at an assignment meeting its constraints |
| `Certificates/NormCubical.v` | written | The `Normalization.v` of C1b, C1b-SNe, C1c, C2 and C3, C2-Plain's `Soundness.v` and `NbeCompleteness.v`, C4's and C5's `Soundness.v`, and C4-SNe's `Normal.v` |
| `Certificates/DecDependent.v` | written | The `Decidability.v` and `ConvDecisionClosed.v` of D1, D2 and D2-W, the `Decidability.v` of D3 and D5, which holds both since 2026-11-19, D4's contexts, and D5-Sig's `Signature/Decidability.v` |
| `Certificates/DecCubical.v` | written | The `Decision.v`, `CheckerDecision.v` and `FaceDecision.v` of C1a, C1a-Conj, C1b, C1b-SNe and C1c |
| `Certificates/DecGlue.v` | written | C2's `Decision.v` and `CheckerDecision.v`, for its Dec cell, after `DecCubical.v`'s certificate of C1c |
| `Certificates/DecGluePlain.v` | written | C2-Plain's `FaceDecision.v` and `CheckerDecision.v`, for its Dec cell, after `DecGlue.v`'s certificate of C2 |
| `Certificates/DecCircle.v` | written | C3's `Decision.v` and `CheckerDecision.v`, for its Dec cell, after `DecGlue.v`'s certificate of C2 |
| `Certificates/DecUniversesSNe.v` | written | C4-SNe's `Decision.v` and `CheckerDecision.v`, for its Dec cell, after `DecCubical.v`'s certificate of C1b-SNe |
| `Certificates/DecUniverses.v` | written | C4's `FaceDecision.v` and `CheckerDecision.v`, for its Dec cell, after `DecCircle.v`'s certificate of C3 |
