# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.
The pilot (p1) of [`cubical-reuse.md`](cubical-reuse.md) is done. Its
second pilot, (p1b), runs before the parts below (owner request of
2026-11-13, decisions.md); they resume once its note is written.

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
    - (I3) the Kan predicate at identity types, whose compositions
      evaluate through `vcom_id` (read stage by stage in
      `NbeComId.v`, stuck in `NbeComIdNe.v`) and whose pair's
      cofibration is `vidcof`'s: against an identity type and along
      a line, as `NbeKanSum.v` gives it at sums, and against every
      right side, as `NbeKanSumAny.v`. In parts, after the relation
      read at `cper` (`NbeKanIdLaws.v`):
      - (I3c) the paths, which `NbeIdOutPart.v` relates to the right
        side's composition at the path type: constant at the left end
        where `vidcof`'s cofibration holds. Route, drafted 2026-11-12:
        where the composition reads at `σ` a pair whose cofibration
        holds at `s`, at `s ∘ σ` along a trivial direction its base,
        and otherwise on the cofibration its tube at the target, is a
        pair whose cofibration holds at the identity stage (by cases at
        `σ`; off both, `vidcof`'s disjuncts, through `com_tube_at` at
        the clause and the tube's `cstab` at `dscons y s`); then the
        path is related to `a0` by `cper_glue` at `A`, one later stage
        at a time, from those pairs' own clause, as `glue_id_cof`.
      - (I3d) the cofibration: `vidcof`'s at a later stage satisfied
        exactly where its shift is (`cstab`), as `NbeSumStab.v`, and on
        both sides alike.
      - (I3e) `ckan_at_id` against an identity type, and `ckan_line_id`,
        as `NbeKanSumEnds.v`, `NbeKanSumInj.v`, `NbeKanSumNe.v` and
        `NbeKanSum.v`.
      - (I3f) an identity type against every right side, as
        `NbeKanSumAny.v`.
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
