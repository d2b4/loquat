# Plan: Cons and Norm certificates

The parts of the owner request of 2026-11-16 on Cons and Norm
certificates ([decisions.md](../process/decisions.md), whose entry
gives the request's text), taken in the coherence slot as the map's
"Coherence defects" entry points here. Each part leaves `make verify`
green and may split further. Delete this file in the batch that lands
its last part. Not in scope: Safe, Stab and Bound certificates,
renames, any all-column bundle.

- (c5) The Norm certificates, of the record `Normalizing`
  (`LibCert/Normalizing.v`), whose cells `check_map.py` holds pending.
  The report of fit, made before any certificate: every present Norm
  cell fits. The closed systems of
  sections 1 to 5 give `unit` as their contexts, their reduction as the
  relation and their values as normal forms; NumFuzz binds its
  parameters before the colon; Session's types are `unit` and its normal
  processes those with a subject, by its top-level cut elimination.
  Section 6 gives weak-head normalisation (`normalising`, through
  `inhabited`); deep normalisation is a predicate of a term, not a
  relation to a normal one, so it stays outside the certificate. D4's
  contexts are D3's after its axioms, as in its Dec certificate, and
  D5-Sig's are signatures. Section 7 relates a term to its normal form
  by judgmental equality, at the type's shape; C2-Plain and C4 fit only
  loosely, by `nf_of`, the relation of a term to readback's output, since
  their normal Glue types are not well typed, so their normal forms are
  readback's outputs. No cell needs an exception. Left, each removing its
  cells from `CERT_PENDING`:
  - (c5b) the certificates of sections 1 to 5, in the new
    `Certificates/NormNonDependent.v`.
  - (c5c) those of section 6, in `Certificates/NormDependent.v`.
  - (c5d) those of section 7, in `Certificates/NormCubical.v`.
- (c6) In `audit/cells.txt` the certificate comes first, and no entry's
  last name starts with `_`; `check_map.py` checks it.
- (c7) Report after Norm whether a Safe certificate would have been
  used.
