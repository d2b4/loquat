# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.
The pilots (p1) and (p1b) of [`cubical-reuse.md`](cubical-reuse.md)
and its part (p3), which ran before the parts below (owner decisions of
2026-11-13, decisions.md), are done.
Norm finishes by copy and edit (owner decision of 2026-11-16,
decisions.md, item 1): of C4's files only
`FaceNormalization.v` ((n5e2)) is left to copy, the rest being new. Checkpoint: if
Norm is still open after about 120 commits whose subject begins
"C5:", counted after `e8175606`
(`git log --oneline e8175606..main | grep -c ' C5:'`), the batch that
reaches the count records where Norm stands in the backlog and says so
in its commit message.

- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line. Its parts, in order, after
  C4's files of the same names:
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it. The batch that copies `FaceNormalization.v`,
    which C4's audit line for Norm needs, adds it to the exemption of
    Norm's copies from the no-copy check (`NORM_EXEMPT` in
    `scripts/check_standards.py`), for C5 only (owner decision of
    2026-11-19 on C5's Norm and (p4), in
    `docs/process/decisions.md`). Cons follows Norm with no copy.
    - (n5e2) C4's `FaceNormalization.v`, the Norm certificate in
      `Certificates/NormCubical.v`, `audit/cells.txt`'s C5 Norm line
      and the map's cell.
  The `dup (face_mgu e)` sites of C4's `GluingKanEl.v` are restated over
  clauses as C5's `GluingReifyS1.v` and `GluingComBool.v` restate
  `decide_face_shift` (`face_mgu C`, a `clause_ok C = true`
  premise, `clause_tail_sat`). C5's `s1per_rb` asks for regular
  computations (`creg`) where C4's asked for `cmono`; a caller with only
  `cmono` needs a circle-only readback invariance under `vrel` instead.
