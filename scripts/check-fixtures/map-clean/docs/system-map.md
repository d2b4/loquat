# System map

A fixture map.

## 1. Simple types

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| STLC with booleans (`STLC/`) | present | present | partial (weak) | present | present (canonicity) | n/a | present |
| D1. A dependent row (`MLTT/`) | present | present | absent | present | present | n/a | present |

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
  continued, line 11.
  continued, line 12.
  continued, line 13.
  continued, line 14.
- Its Safe is partial.
- D1 has a note.
  continued, line 2.

## Features and their libraries

A table outside the numbered sections, which the check does not read
as system rows.

| Feature | Systems | Library file | Restated in |
| --- | --- | --- | --- |
| X1. Booleans (`LibX/`) | present | `LibX/Bool.v` | — |
| Certificates | every row | `Certificates/Cons.v` (`Cons`), `Certificates/D*.v`, `Certificates/` | — |

## Coherence defects

None.
