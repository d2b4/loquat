# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.
The pilot (p1) of [`cubical-reuse.md`](cubical-reuse.md) is done. Its
second pilot, (p1b), and then its part (p3) run before the parts below
(owner decisions of 2026-11-13, decisions.md); they resume once (p3)
is done.

- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line. Its parts, in order, after
  C4's files of the same names:
  - (n5d) The gluing relation and its laws, C4's `Gluing*.v`, in
    parts, in order (C4's import order of its `Gluing*.v` files):
    - (n5d2) The clauses and the family, C4's `GluingClauses.v` and
      `Gluing.v`, with clauses at C5's new types: the natural numbers,
      the empty type and unit as `bool`'s (each reading a normal form
      of the term); sums and identity types with their parts at every
      renaming and stage, as `teq_sum` and `teq_id` hold them, an
      injection's payload glued at its part, and an identity type's
      pair's path glued at its path type. `NfOf.v`'s clause at a pair
      of an identity type asks for its type's endpoints related to
      normal forms and its path constant under its cofibration
      (`T_idpair`'s premise), which the gluing at identity types is to
      give.
    - (n5d3) The laws proved by induction on the family, C4's files
      from `GluingEnvStage.v` to `GluingTotal.v`, each with cases at
      the new clauses.
    - (n5d4) Reflection and reification, C4's `GluingReflect*.v`, and
      the semantic judgments (`GluingSemantic.v`, `GluingEnv*.v`).
    - (n5d5) The rules, C4's files from `GluingBranch.v` to
      `GluingFundamental.v`, with the rules of C5's new types.
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it.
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
