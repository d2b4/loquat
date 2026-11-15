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
          unit are leaves, `GluingKanGnf.v`; sums are `GluingKanSum.v`'s
          `gkan_sum`, from their parts):
          - (n5d5c6c) identity types, from their parts, in parts, in order
            (the stuck composition, glued as a neutral where the base and
            the tube at every consistent clause are not all pairs, is
            `GluingComIdNe.v`'s `gcom_id_ne`; where they are all pairs,
            the facts that GluingComIdClauses.v's `com_id_pair_clauses`
            takes are GluingIdClausePairs.v's `gip_clauses` (the tube's
            pairs), GluingIdPart.v's `gip_base` (the base's),
            GluingIdOverlap.v's `gio_overlap` (their agreement at the
            unifier of two clauses joined) and GluingIdSource.v's
            `gis_source` (the paths at the source equal to the base's)):
            - (n5d5c6c3) `gkan_id`, as `gkan_sum`, in parts, in order (the
              base's path and the tube's system of paths glued at the
              environment of the composition at the path type are
              GluingIdEnv.v's `gie_base` and `gie_tube`; the premises of
              the composition at the path type are GluingIdPrem.v's
              `gid_path_prem`, and the path of the composition at the
              identity type, glued at the line's path type, is
              GluingIdOut.v's `gid_out`):
              - (n5d5c6c3d) `gkan_id`, in parts, in order (the cofibration
                that the composition reads, where its base and its tube at
                every consistent clause read pairs, is equivalent to
                `com_id`'s joined one: GluingIdCof.v's `gid_cof`):
                - (n5d5c6c3d2) `gkan_id`, by the case split of NbeKanIdNe.v's
                  `id_kan_com`, as GluingKanSum.v's `gkan_sum`.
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
