# Plan: Cons and Norm certificates

The parts of the owner request of 2026-11-16 on Cons and Norm
certificates ([decisions.md](../process/decisions.md), whose entry
gives the request's text), taken in the coherence slot as the map's
"Coherence defects" entry points here. Each part leaves `make verify`
green and may split further. Delete this file in the batch that lands
its last part. Not in scope: Safe, Stab and Bound certificates,
renames, any all-column bundle.

- (c4) The map's Cons cell text uses the record's word; C1b to C4
  become "non-degeneracy"; `check_map.py` checks it.
- (c5) Norm, after Cons: one record, "each typed term is related to a
  normal one". First report which cells do not fit, then write the
  certificates, checked as in (c2).
- (c6) In `audit/cells.txt` the certificate comes first, and no entry's
  last name starts with `_`; `check_map.py` checks it.
- (c7) Report after Norm whether a Safe certificate would have been
  used.
