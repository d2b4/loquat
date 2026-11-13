# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - The Kan predicate along every line at C5's sum and identity
    types, which C4's `NbeKanLineAll.v` needs for its cases there,
    with `NbeKanUnit.v`'s, `NbeKanEmpty.v`'s and `NbeKanNat.v`'s at
    unit, the empty type and `nat`; the rest of the path to the
    fundamental lemma (`NbeStatTeq.v`'s motive at every derivation)
    waits on that file. Compositions at sums and identity types
    evaluate through `vcom_sum` and `vcom_id`, as compositions at
    decodings through `vcom_el` (`NbeComEl.v`, `NbeComElNe.v`):
    - (S3) the relation at a sum at a composition, read stage by
      stage by `NbeComSum.v` and, where stuck, by `NbeComSumNe.v`:
      `sum_at` at every renaming and stage with its heads persisting
      (`cstab`), the payloads related by the predicate at the parts,
      and the neutral clause by `NbeSumRel.v`; so `ckan_at_sum` and
      `ckan_line_sum`. In parts:
      - (S3d) `ckan_at_sum` against a sum, and `ckan_line_sum`:
        - (S3d2) the two compositions related at the sum by
          `NbeCperStat.v`'s `cper_reflect`, one stage at a time:
          along a trivial direction and on the cofibration by
          `NbeKanSumEnds.v`'s `sum_kan_ends` at the stage
          (`ckan_prem_shift`), and elsewhere:
          - (S3d2b) where the base and the tube at every consistent
            clause read injections into one part, related at the sum
            by `cper_sum_intro`, their heads kept by `NbeSumStab.v`'s
            `cstab_com_sum`, the payloads related through
            `NbeSumOutPart.v`'s `cper_sum_out_part` (on the right side
            with itself too) at every renaming and stage, and no
            neutral read.
          - (S3d2c) otherwise both read one neutral (`NbeComSumNe.v`'s
            `rcof_com_sum_reflect` on both sides, the readbacks equal
            by `NbeKanPremRb.v`, the clauses as `NbeKanRightRead.v`'s
            `rd_faces`), so `cneu` on both; the cases split by the
            base's relation at the sum and the tube's at each clause.
        - (S3d3) `ckan_at_sum` from (S3d2) and `NbeKanSumEnds.v`'s
          `sum_kan_tube` and `sum_kan_base`, and `ckan_line_sum`.
      - (S3e) a sum against every right side, as
        `NbeKanSigmaAny.v` for Σ.
    - (I1)-(I3) the same at identity types through `vcom_id`, whose
      pair's cofibration is `vidcof`'s: read stage by stage as
      `NbeComSum.v` and `NbeComSumNe.v` read sums, then (S3) there.
    `NbeKanValid.v`'s `ckv` and `NbeKanValidParts.v`'s `cvalid` have
    their clauses at the new types.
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
