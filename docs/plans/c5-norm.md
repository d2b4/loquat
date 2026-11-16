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
      - (n5d5e) The rules of the natural numbers, the empty type, unit,
        sums and identity types, new, then the fundamental lemma
        (`GluingFundamental.v`), in parts, in order:
        - (n5d5e2) The natural numbers' recursor, read at the context
          extended by the scrutinee as GluingS1indIh.v reads [s1ind]
          (the scrutinee a term of the substitution's codomain glued to
          a computation, its predecessor [tpred u] glued to [cpred X] by
          `GluingNatPred.v`), in parts, in order:
          - (n5d5e2b) The motive of the induction and its cases at
            zero and at a neutral, in parts, in order (the case at zero
            under a glued substitution is `GluingNatrecZero.v`):
            - (n5d5e2b2) The step at the closure a neutral [natrec]
              reads it in, under the predecessor's variable and the
              recursive call reflected at the motive: its readback and
              the normal form it is related to, as
              `GluingS1indBranch.v`'s `gl_loop_branch`.
            - (n5d5e2b3) A neutral scrutinee, as `GluingIf.v`'s
              `gif_ne`; then the motive of the induction, with the
              rule's motive, base and step weakened under the
              scrutinee, and its cases at a scrutinee reading zero and
              a neutral at the identity stage.
          - (n5d5e2c) Its case at a successor, through the step under
            the predecessor and the recursive call, and the induction on
            the scrutinee's well-founded predecessors (NbeNwf.v's
            `nwf`), since the recursive call must be glued at every
            later stage, where the predecessor can read a longer numeral.
          - (n5d5e2d) The rule `gsem_T_natrec`.
        - (n5d5e3) Sums: formation, the injections, the eliminator and
          the code.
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
