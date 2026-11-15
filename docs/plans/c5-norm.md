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
    - (n5d3) The laws proved by induction on the family after
      `GluingExt.v`, C4's files from `GluingFamilyMove.v` and
      `GluingTotal.v` to `GluingUnglue.v` in its import order, each
      with cases at the new clauses (sums and identity types under
      renaming, as `GluingClausesRen.v` has Π and Σ). `NfOf.v`'s clause
      at a pair of an identity type asks for its type's endpoints
      related to normal forms and its path constant under its
      cofibration (`T_idpair`'s premise), which the clause at identity
      types of `GluingClauses.v` gives.
    - (n5d4) Reflection and reification, C4's `GluingReflect*.v`, and
      the semantic judgments (`GluingSemantic.v`, `GluingEnv*.v`).
    - (n5d5) The rules, C4's files from `GluingBranch.v` to
      `GluingFundamental.v`, with the rules of C5's new types.
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it.
  The `dup (face_mgu e)` sites of C4's `GluingComBool.v` and
  `GluingKanEl.v` are restated over clauses as C5's `GluingReifyS1.v`
  restates `decide_face_shift` (`face_mgu C`, a `clause_ok C = true`
  premise, `clause_tail_sat`). C5's `s1per_rb` asks for regular
  computations (`creg`) where C4's asked for `cmono`; a caller with only
  `cmono` needs a circle-only readback invariance under `vrel` instead.
