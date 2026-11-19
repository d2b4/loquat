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
        - (n5d5e4) Identity types, in parts, in order:
          - (n5d5e4c) J: the rule `gsem_T_idJ`, by the cases of the
            scrutinee's head, a pair or a neutral, as `gsem_T_sumrec` is,
            in parts, in order:
            - (n5d5e4c3) The rules `idJ_pair` uses, over the guarded
              gluing judgments, after NbeSemGuardPath.v to
              NbeSemGuardTransport.v, their model facts, types'
              relations and ties read off GluingGuardEnv.v, in parts, in
              order:
              - (n5d5e4c3g) `scontr_path` and transport, after
                NbeSemGuardSgen.v to NbeSemGuardTransport.v, the
                transport's composition by GluingGuardComLine.v's
                `ggsem_com_subst1`, in parts, in order (the guarded
                judgments along a substitution of dimensions,
                GluingGuardDsubst.v, are done):
                - (n5d5e4c3g2) The data and `sgen_line`: the gluing
                  data of a pair, NbeSemGuardSdata.v's `cgsdata` with
                  `A`, `a0` and `a1` judged unguarded at `P :: Γ`, the
                  path's guarded gluing judgment and its constancy
                  under the pair's cofibration at each guarded glued
                  substitution, as GluingGuardIdPair.v's
                  `ggsem_T_idpair` asks it; ScontrData.v's `sdata` at
                  each guarded instance; the tube by
                  GluingGuardSplit.v's `ggsem_T_split`, its instances
                  typed by ScontrLine.v; `sgen_line` by
                  GluingGuardComLine.v's `ggsem_com_line`, after
                  NbeSemGuardSgen.v.
                - (n5d5e4c3g3) `scontr_path`, after
                  NbeSemGuardScontr.v: the pair at the singleton type
                  by GluingGuardSigma.v's `ggsem_T_pair_singleton` and
                  GluingGuardIdPair.v's `ggsem_T_idpair`, the path by
                  GluingGuardPath.v's `ggsem_T_plam`.
                - (n5d5e4c3g4) Transport, after
                  NbeSemGuardTransport.v, by `ggsem_com_subst1`.
            - (n5d5e4c4) `idJ_under` in the guarded gluing judgments,
              after NbeSemGuardIdJ.v and NbeSemGuardWk.v; and `idJ` of
              the variable under a glued substitution whose head reads a
              pair, glued as `idJ_under` at the substitution consing the
              pair's path.
            - (n5d5e4c5) `idJ` at a head reading a neutral: the motive
              and base read back under the variables reflected at the
              neutral's closure, and the neutral `idJ` reflected, after
              GluingSumrecMotive.v to GluingSumrecNeVar.v.
            - (n5d5e4c6) The rule `gsem_T_idJ`, after
              GluingSumrecRule.v.
        - (n5d5e5) The fundamental lemma (`GluingFundamental.v`).
  - (n5e) Soundness and normalization, C4's `Soundness.v` and the
    files that read it.
  The `dup (face_mgu e)` sites of C4's `GluingKanEl.v` are restated over
  clauses as C5's `GluingReifyS1.v` and `GluingComBool.v` restate
  `decide_face_shift` (`face_mgu C`, a `clause_ok C = true`
  premise, `clause_tail_sat`). C5's `s1per_rb` asks for regular
  computations (`creg`) where C4's asked for `cmono`; a caller with only
  `cmono` needs a circle-only readback invariance under `vrel` instead.
