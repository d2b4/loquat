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
| `LibCert/Consistency.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, item 1), after the Dec column's [Decider] (Decider.v). |
| `LibCert/Decider.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md), after the characterization of a decision procedure by [reflect] in the Stdlib's [Bool]. |
| `LibCert/Normalizing.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, item 5), after the Cons column's records (Consistency.v). |
| `LibCert/PropDeciders.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md), after LibCert's [TypeDeciders.v]. |
| `LibCert/TypeDeciders.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md), after the shape of LogRel-Coq's [theories/Decidability.v] at commit 9ca549d, whose one procedure, [check], decides typing given derivations of a well-formed context and type and returns a derivation or a refutation. D1 restates it and writes its other procedures, for well-formedness and conversion, to return a derivation or a refutation as it does. |

## Certificates

One certificate for each `present` cell of the columns `LibCert`
covers, built from the cell's own theorems. Written here. No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Certificates/ConsCubical.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, items 2 and 3); each certificate restates its system's [Consistency.v] or [Canonicity.v]. |
| `Certificates/ConsDependent.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, items 2 and 3); each certificate restates its system's [Consistency.v] or [Canonicity.v], D4's MLTTUnivalence_to_MLTTTarget.Consistency and D5's MLTTTarget.ExcludedMiddleCons and MLTTTarget_to_CartesianTarget.Consistency. |
| `Certificates/ConsNonDependent.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, items 2 and 3); each certificate restates its system's Cons theorem. |
| `Certificates/DecCircle.v` | written | Written here, following [DecGlue.v]'s certificate of C2, unchanged but for its names; it restates C3's [Decision.v] and [CheckerDecision.v]. |
| `Certificates/DecCubical.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md); each certificate restates its system's [Decision.v], [CheckerDecision.v] and [FaceDecision.v]. |
| `Certificates/DecDependent.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md); each bundle restates its system's deciders, those of its [Decidability.v] and, in D1, D2 and D2-W, of its [ConvDecisionClosed.v]. |
| `Certificates/DecGlue.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md), after [DecCubical.v]'s certificate of C1c; it restates C2's [Decision.v] and [CheckerDecision.v]. |
| `Certificates/DecGluePlain.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/decisions.md), after [DecGlue.v]'s certificate of C2; it restates C2-Plain's [FaceDecision.v] and [CheckerDecision.v]. |
| `Certificates/DecNonDependent.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/backlog.md); each certificate restates its system's [check_correct]. |
| `Certificates/DecUniverses.v` | written | Written here, following [DecCircle.v]'s certificate of C3, unchanged but for its names; it restates C4's [FaceDecision.v] and [CheckerDecision.v]. |
| `Certificates/DecUniversesSNe.v` | written | Written here (owner request of 2026-10-22, recorded in docs/process/decisions.md), after [DecCubical.v]'s certificate of C1b-SNe; it restates C4-SNe's [Decision.v] and [CheckerDecision.v]. |
| `Certificates/NormCubical.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, item 5); each certificate restates its system's Norm theorem. |
| `Certificates/NormDependent.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, item 5); each certificate restates its system's [Normalisation.v]. |
| `Certificates/NormNonDependent.v` | written | Written here (owner request of 2026-11-16, recorded in docs/process/decisions.md, item 5); each certificate restates its system's Norm theorem. |
