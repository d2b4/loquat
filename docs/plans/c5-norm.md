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
    - (n5d5) The rules, C4's files from `GluingBranch.v` to
      `GluingFundamental.v`, with the rules of C5's new types, in parts,
      in order (C4's import order of the files that
      `GluingFundamental.v` needs):
      - (n5d5c) The Kan predicate of the gluing relation, C4's
        `GluingKanBound.v` to `GluingKanAll.v`, with its cases at C5's
        new types, which are new proofs, in parts, in order (C4's import
        order):
        - (n5d5c6) The Kan predicate at the lines of C5's new types,
          new, in parts, in order (the natural numbers, the empty type and
          unit are leaves, `GluingKanGnf.v`):
          - (n5d5c6b) sums, from their parts, in parts, in order (the
            equations of a composition whose base and tube are injections
            on one side are `GluingComSumEq.v`'s `com_sum_inj`; the stuck
            composition, glued as a neutral where they are not, is
            `GluingComSumNe.v`'s `gcom_sum_ne`):
            - (n5d5c6b3) the composition reading an injection, in parts,
              in order (the premises of the composition at the part, of
              the tube's projection and the base's payload under the
              payloads, are `GluingSumPrem.v`'s `gsum_part_prem`):
              - (n5d5c6b3b) its payload glued at the part at every later
                stage, by the part's Kan predicate at the payloads'
                environment, as NbeSumOut.v and NbeSumOutPart.v relate it
                in the completeness model, with `com_sum_inj`'s equation;
              - (n5d5c6b3c) `gkan_sum` over the stages: `gcom_sum_ne`
                where the base and the tube do not read injections into
                one part, (n5d5c6b3b) where they do;
          - (n5d5c6c) identity types, from their parts.
        - (n5d5c7) The induction over valid lines with its cases at C5's
          new types: C4's `NbeUnatOfTeq.v` to `GluingKanAll.v`.
      - (n5d5d) The circle's eliminator, C4's `GluingS1Stuck.v` to
        `GluingS1indRule.v`.
      - (n5d5e) The rules of the natural numbers, the empty type, unit,
        sums and identity types, new, then the fundamental lemma
        (`GluingFundamental.v`).
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it.
  The `dup (face_mgu e)` sites of C4's `GluingKanEl.v` are restated over
  clauses as C5's `GluingReifyS1.v` and `GluingComBool.v` restate
  `decide_face_shift` (`face_mgu C`, a `clause_ok C = true`
  premise, `clause_tail_sat`). C5's `s1per_rb` asks for regular
  computations (`creg`) where C4's asked for `cmono`; a caller with only
  `cmono` needs a circle-only readback invariance under `vrel` instead.
