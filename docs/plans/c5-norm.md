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
decisions.md, item 1): of C4's files only `GluingFundamental.v` and
`Soundness.v` are left to copy, the rest being new. Checkpoint: if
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
  - (n5d) The gluing relation and its laws, C4's `Gluing*.v`, in
    parts, in order (C4's import order of its `Gluing*.v` files):
    - (n5d5) The rules, C4's files from `GluingBranch.v` to
      `GluingFundamental.v`, with the rules of C5's new types, in parts,
      in order (C4's import order of the files that
      `GluingFundamental.v` needs):
      - (n5d5e) The rules of the natural numbers, the empty type, unit,
        sums and identity types, new, then the fundamental lemma
        (`GluingFundamental.v`), in parts, in order:
        - (n5d5e3) Sums, in parts, in order:
          - (n5d5e3b) The eliminator, in parts, in order:
            - (n5d5e3b3) At a head reading a neutral (which the sum's
              gluing clause holds as a neutral form, `ne_of`), in parts,
              in order:
              - (n5d5e3b3b) The motive read back under the variable
                reflected at the sum, and the branches under the
                variables reflected at the parts, each with the normal
                form it is related to (as `gnatrec_base` and
                `gl_natrec_step` are), the variables reflected at the
                neutral's closure related to those at the sum's
                (NbeSumVar.v).
              - (n5d5e3b3c) The reflection of the `sumrec` of those
                readbacks (`no_sumrec`, `rcof_sumrec_ne`, `glu_reflect`,
                `glu_along`), for a scrutinee of `Γ` as `gnatrec_ne`,
                then at the variable under a glued substitution, the
                parts weakened under their binders.
            - (n5d5e3b4) The rule `gsem_T_sumrec`, by the cases of
              `gsum_head`, moved along the model to the instance's
              closure, as `gsem_T_natrec` is.
        - (n5d5e4) Identity types: formation, pairs, J and the code.
        - (n5d5e5) The fundamental lemma (`GluingFundamental.v`).
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it.
  The `dup (face_mgu e)` sites of C4's `GluingKanEl.v` are restated over
  clauses as C5's `GluingReifyS1.v` and `GluingComBool.v` restate
  `decide_face_shift` (`face_mgu C`, a `clause_ok C = true`
  premise, `clause_tail_sat`). C5's `s1per_rb` asks for regular
  computations (`creg`) where C4's asked for `cmono`; a caller with only
  `cmono` needs a circle-only readback invariance under `vrel` instead.
