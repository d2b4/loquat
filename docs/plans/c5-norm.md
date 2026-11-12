# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - Gluing at identity types and the motive `cstat` there, as at sums
    (`NbeSumGlue.v`, `NbeStatSum.v`), from reflection, readback,
    definedness and type readback there (`NbeReflectId.v`,
    `NbeRbId.v`) and the clause `id_at` of a glued computation
    (`NbeIdGluePath.v`), next: the clause of a pair's cofibration, by
    gluing at the underlying type at each stage where the cofibration
    holds (so that the motive keeps the hypotheses on `U` it has at the
    other types), then `cglue_id`, and the motive `cstat_id`. C4's
    `NbeStatTeq.v` asks the motive at every constructor of `teq_`. C4's
    `NbeComStage.v` asks its laws of `rsys` restated over clauses
    (`clause_ok`, `face_mgu`), and `NbeSemJudg.v` C1a-Conj's `sat` on
    lists of hypotheses. C4's `NbePerSb.v`, later (for the Kan
    clauses), asks `NbePerMove.v`'s laws of related substitutions
    (`NbeSbClo.v`), those at the new types too, as `NbeSimSumId.v` has
    them for similarity.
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
