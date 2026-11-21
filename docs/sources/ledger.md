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
([`../standards/licensing.md`](../standards/licensing.md)).

The rows are kept in the files of `ledger/`, one per system:

- [`ledger/Simple.md`](ledger/Simple.md): the systems of map sections
  1 to 5 (STLC, SystemT, STLC_Intrinsic, STLC_Scoped, STLC_NbE,
  SystemF, Linear, Graded, Fuzz, NumFuzz, Cost, AARA, Session) and their
  libraries LibSteps, LibGrades and LibRen.
- [`ledger/LibLogRel.md`](ledger/LibLogRel.md): the library LibLogRel.
- [`ledger/Certificates.md`](ledger/Certificates.md): the library
  LibCert and the certificates of the map's cells, `Certificates`.
- [`ledger/MLTT.md`](ledger/MLTT.md): D1.
- [`ledger/MLTTSigmaId.md`](ledger/MLTTSigmaId.md): D2.
- [`ledger/MLTTUniverses.md`](ledger/MLTTUniverses.md): D3.
- [`ledger/MLTTUnivalence.md`](ledger/MLTTUnivalence.md): D4.
- [`ledger/MLTTTarget.md`](ledger/MLTTTarget.md): D5.
- [`ledger/MLTTTarget_Ind.md`](ledger/MLTTTarget_Ind.md): D5-Ind.
- [`ledger/MLTTSigmaId_WeakJ.md`](ledger/MLTTSigmaId_WeakJ.md): D2-W.
- [`ledger/MLTTSigmaId_WeakJ_to_MLTTSigmaId.md`](ledger/MLTTSigmaId_WeakJ_to_MLTTSigmaId.md):
  the translation of D2-W into D2.
- [`ledger/MLTTTarget_to_CartesianTarget.md`](ledger/MLTTTarget_to_CartesianTarget.md):
  the translation of D5 into C5.
- [`ledger/CartesianInterval.md`](ledger/CartesianInterval.md): C1a,
  the Cartesian interval and its cofibrations.
- [`ledger/CartesianInterval_Conj.md`](ledger/CartesianInterval_Conj.md):
  C1a-Conj, C1a's cofibrations with conjunction.
- [`ledger/LibCubical.md`](ledger/LibCubical.md): the shared cubical
  library LibCubical.
- [`ledger/CartesianPaths.md`](ledger/CartesianPaths.md): C1b, path
  types and Kan composition over booleans.
- [`ledger/CartesianPaths_SNe.md`](ledger/CartesianPaths_SNe.md):
  C1b-SNe, C1b's fragment without Kan composition, normalized with
  stabilized neutrals.
- [`ledger/CartesianPiSigma.md`](ledger/CartesianPiSigma.md): C1c, C1b
  with Π and Σ types.
- [`ledger/CartesianGlue.md`](ledger/CartesianGlue.md): C2, C1c with
  Glue types.
- [`ledger/CartesianGlue_Plain.md`](ledger/CartesianGlue_Plain.md):
  C2-Plain, C2's fragment of booleans, `if` and Glue types.
- [`ledger/CartesianCircle.md`](ledger/CartesianCircle.md): C3, C2 with
  the circle.
- [`ledger/CartesianUniverses.md`](ledger/CartesianUniverses.md): C4,
  C3 with universes.
- [`ledger/CartesianUniverses_SNe.md`](ledger/CartesianUniverses_SNe.md):
  C4-SNe, C1b-SNe's fragment with one universe of codes.
- [`ledger/CartesianTarget.md`](ledger/CartesianTarget.md): C5, C4
  with natural numbers, the empty type, unit, sums and identity types.
- [`ledger/FeaturePilot_Classes.md`](ledger/FeaturePilot_Classes.md):
  the products of the feature pilot in its version of one class per
  former.
- [`ledger/FeaturePilot_Indexed.md`](ledger/FeaturePilot_Indexed.md):
  the products of the feature pilot in its version of one syntax
  indexed by a feature record.
- [`ledger/FeaturePilot_Modules.md`](ledger/FeaturePilot_Modules.md):
  the products of the feature pilot in its version of one module type
  per former.
- [`ledger/Audit.md`](ledger/Audit.md): the audit files under `audit/`.

The rows are to be generated (owner decision of 2026-11-20, option
(a) of the question on the ledger): a script in `make verify`
generates the rows from the files' headers; each ledger file keeps its
preamble; the 23 `ported` headers say "Ported from"; the Follows
cells' notes and history are dropped, and git keeps them. Until that
script lands, the rows are kept by hand as below.

A new file's row goes in its system's file. A new system gets a new
file, named after its directory under `theories/`, and a line here; a
new system of map sections 1 to 5 may instead join `ledger/Simple.md`.

A row's Follows cell stays short, at most about 120 characters. Longer
text goes in a numbered note under the section's table, and the cell
ends with the note's number in brackets, as `[3]`; the note continues
the cell's text.
