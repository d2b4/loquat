# System map

A fixture map.

## 1. Simple types

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| STLC with booleans (`STLC/`) | present | present | present | absent | n/a | n/a | absent |
| STLC, scoped (`STLC_Scoped/`) | present | partial | absent | absent | n/a | n/a | absent |
| STLC, short row (`STLC_Short/`) | present | present |

Notes.
- STLC follows a textbook.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
- Its Safe is proved twice.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
- STLC_Scoped is the scoped variant.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
- STLCX names no row: the longest key must end at a word's end.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
  continued, line 17.
  continued, line 18.
  continued, line 19.
  continued, line 20.
- In the first row, a further note.
  continued, line 2.
  continued, line 3.
- The second row has more.
  continued, line 2.
  continued, line 3.
- The fourth row is not there.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
  continued, line 17.
  continued, line 18.
  continued, line 19.
  continued, line 20.
  continued, line 21.
  continued, line 22.
  continued, line 23.
  continued, line 24.
  continued, line 25.
  continued, line 26.
  continued, line 27.
  continued, line 28.
  continued, line 29.
  continued, line 30.
- Section notes name no row.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
  continued, line 17.
  continued, line 18.
  continued, line 19.
  continued, line 20.
  continued, line 21.
  continued, line 22.
  continued, line 23.
  continued, line 24.
  continued, line 25.
  continued, line 26.
  continued, line 27.
  continued, line 28.
  continued, line 29.
  continued, line 30.

## 2. One row

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Session types (`Session/`) | present | absent | absent | absent | absent | absent | absent |

- The row has notes.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
Ended.
- Its notes went on.
  continued, line 2.

## 6. Dependent types

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| D3. Universes (`MLTTUniverses/`) | present | present | relative | present | present | n/a | present |
| D4. Target (`MLTTTarget/`) | present | partial | present | absent | n/a | n/a | absent |
| D5. Built from D3 (`MLTTUnivalence/`) | present | present | (none) | present | present | present | partial |

- D3 is the base row.
  continued, line 2.
- D4 has a long note.
  continued, line 2.
  continued, line 3.
  continued, line 4.
  continued, line 5.
  continued, line 6.
  continued, line 7.
  continued, line 8.
  continued, line 9.
  continued, line 10.
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
  continued, line 15.
  continued, line 16.
  continued, line 17.

## 7. Certificates

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| C1a. Not a record (`CartesianInterval/`) | present | absent | absent | absent | absent | n/a | present |
| C1b. A custom index, and a Cons record for Norm (`CartesianPaths/`) | present | absent | absent | present | present | n/a | present |
| C1c. Another system's judgment, and another record's word (`CartesianPiSigma/`) | present | absent | absent | absent | present (canonicity) | n/a | present |
| C2. No such definition (`CartesianGlue/`) | present | absent | absent | absent | present | n/a | present |
| C3. Two certificates (`Circle/`) | present | absent | absent | absent | absent | n/a | present |
| C4. An explicit index (`Universes/`) | present | absent | absent | absent | absent | n/a | present |

## Features and their libraries

| Feature | Systems | Library file | Restated in |
| --- | --- | --- | --- |
| Missing | C1a | `Certificates/Missing.v`, `Certificates/None*.v`, `NoSuchDir/`, `Certificates/Bad.v` | — |
| Not paths | C1b | `name`, `*Prop.v` | — |

## Coherence defects

None.
