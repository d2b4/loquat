# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - The fundamental lemma, from the motive at every derivation
    (`NbeStatTeq.v`), next. Of C4's files on its path, those whose
    imports C5 now has are `NbeKanAlignTube.v`, `NbeKanCof.v`,
    `NbeKanEl.v`, `NbeKanIcomContr.v`, `NbeKanIcomTube.v`,
    `NbeKanRightLayers.v` and `NbeKanUHyps.v`, and `NbeComElNe.v`,
    which reads a stuck composition at a decoding on the faces of its
    cofibration, which C5 reads at consistent clauses. C4's
    Kan predicate at every valid line (`NbeKanLineAll.v`) needs cases at
    C5's natural numbers, empty, unit, sum and identity types, which
    `NbeKanValid.v`'s `ckv` now reads; `NbeKanLine.v` has those at
    `bool`, paths and Σ, `NbeKanLinePi.v` at Π and `NbeKanLineGlue.v`
    at Glue types.
    C4's readings of a stuck composition on
    faces (C1a's `StageCases.v`) are C5's at consistent clauses
    (`NbeStageCases.v`, as in `NbeComRead.v`). C4's `ReadingOrder.v` is C5's
    `CodeOrder.v`.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
  C4's `GluingReifyS1.v` breaks under clauses here, whatever (n4)'s
  route: `rsys_nfsys` needs a `clause_ok C = false` case giving
  `nfs_absurd` (check `NormalForms.v`'s `clause_absurd` against
  `clause_not_ok`'s `entails [conj C] cbot`); `decide_face_shift` uses
  the dup-specific `csubst_up_shift`, to restate as `decide []
  (csubst (face_mgu C) (cshift a)) = true` for consistent `C` from
  `clause_tail_sat` (`NbeRbS1.v`; check for a Conj analogue of C4's
  `InstanceLaws.sat_entails_nil`); `nf_fhcom`'s entailments by
  `ccanon_entails`, whose premise `gs1_hcom` supplies (it quantifies
  over every `sigma`); and the `dup (face_mgu e)` sites of
  `GluingComBool.v` and `GluingKanEl.v`, restated alike. C5's
  `s1per_rb` asks for regular computations (`creg`) where C4's asked
  for `cmono`; a caller with only `cmono` needs a circle-only readback
  invariance under `vrel` instead.
