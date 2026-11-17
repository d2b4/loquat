# Plan: Cons and Norm certificates

The parts of the owner request of 2026-11-16 on Cons and Norm
certificates ([decisions.md](../process/decisions.md), whose entry
gives the request's text), taken in the coherence slot as the map's
"Coherence defects" entry points here. Each part leaves `make verify`
green and may split further. Delete this file in the batch that lands
its last part. Not in scope: Safe, Stab and Bound certificates,
renames, any all-column bundle.

- (c1) `LibCert/Consistency.v`: records `Consistent` (no closed term of
  the empty type), `NonDegenerate` (two closed terms are not equal) and
  `Canonical` (each closed term of a base type equals a canonical one),
  over a system's own judgments, `Type` judgments through `inhabited`;
  one toy instance each.
- (c2) `check_map.py`: each `present` Cons cell names at least one
  certificate in `Certificates/`, typed by one of the three records and
  naming its own system's judgment; the Dec rule generalised to a table
  of records per column, with a fixture; a cell fitting no record says
  so in its notes and in the check's exception table.
- (c3) Certificates for the 20 present Cons cells, sections 1 to 6
  first, in parts; `check_assumptions.sh` checks them.
- (c4) The map's Cons cell text uses the record's word; C1b to C4
  become "non-degeneracy"; `check_map.py` checks it.
- (c5) Norm, after Cons: one record, "each typed term is related to a
  normal one". First report which cells do not fit, then write the
  certificates, checked as in (c2).
- (c6) In `audit/cells.txt` the certificate comes first, and no entry's
  last name starts with `_`; `check_map.py` checks it.
- (c7) Report after Norm whether a Safe certificate would have been
  used.
