# Plan: Cons and Norm certificates

The parts of the owner request of 2026-11-16 on Cons and Norm
certificates ([decisions.md](../process/decisions.md), whose entry
gives the request's text), taken in the coherence slot as the map's
"Coherence defects" entry points here. Each part leaves `make verify`
green and may split further. Delete this file in the batch that lands
its last part. Not in scope: Safe, Stab and Bound certificates,
renames, any all-column bundle.

- (c3) Certificates for the present Cons cells that `check_map.py`'s
  table `CERT_PENDING` lists, sections 1 to 6 first, in parts, each
  removing its cells from the table; `check_assumptions.sh` checks
  them. A cell fitting no record moves to the table
  `CERT_EXCEPTIONS` instead, and its notes say so. Sections 1 and 2
  are done.
  - (c3a) Cost and Session (sections 4 and 5), in
    `Certificates/ConsNonDependent.v`.
  - (c3b) D1, D2, D2-W, D3 and D5's present cells (section 6).
  - (c3c) C1b, C1b-SNe, C1c, C2, C2-Plain, C3, C4 and C4-SNe
    (section 7).
- (c4) The map's Cons cell text uses the record's word; C1b to C4
  become "non-degeneracy"; `check_map.py` checks it.
- (c5) Norm, after Cons: one record, "each typed term is related to a
  normal one". First report which cells do not fit, then write the
  certificates, checked as in (c2).
- (c6) In `audit/cells.txt` the certificate comes first, and no entry's
  last name starts with `_`; `check_map.py` checks it.
- (c7) Report after Norm whether a Safe certificate would have been
  used.
