# Plan: D4's and D5's Cons under univalence, through C5

D4's Cons, the first open cell of the map in map order, and the part
of D5's under the axioms, go by the route of the owner's decisions of
2026-11-16 and 2026-11-18 (`docs/process/decisions.md`): translate D4
and D5 into C5 and use C5's consistency, with univalence inhabited in
C5; resizing rests on D5's lemma `LEM l -> Resize l`
(present, `MLTTTarget/ExcludedMiddleResize.v`) and on a model on paper. The
univalence step is priced by the experiment
`docs/experiments/univalence-c5.md` at about nine to ten batches of C5
terms and their typing, with no new rule; its parts follow that
experiment's list, in Cohen, Coquand, Huber and Mörtberg's numbering
(arXiv 1611.02108v1). The translation is planned when the univalence
parts land, since what it needs of them is known only then. Delete
this file in the batch that lands its last part; `git log --
docs/plans/d4-d5-cons.md` lists the batches that took parts from it.

- (u3) Corollary 10 (p. 16): the contractibility of
  `Σ (X : U l), Equiv X A`, Lemma 5's converse at a Glue code, with the
  proof of (u2) restricted to the equivalence on its face (the paper's
  footnote 11, p. 32), split:
  - (u3b) the proof of `is_equiv` for `unglue_fun` from
    `CartesianTarget/UaContrExt.v`'s `unglue_contr_ext` and
    `unglue_centre`, and the equivalence `(unglue_fun, that proof)`
    equal to `f` where the cofibration holds, by
    `CartesianTarget/UaUnglueFace.v`'s faces and
    `unglue_contr_ext_face`, with Π's and Σ's η. One batch.
  - (u3c) Corollary 10: the extension of a partial element `(X, e)` of
    `Σ (X : U l), Equiv X A` to `(cglue φ X e A, (u3b)'s equivalence)`,
    equal to it on `φ` by `E_cglue_face` and (u3b), and the
    contractibility by Lemma 5's line at `(i = 0) ∨ (i = 1)`, as
    `CartesianTarget/UaUnglueEquiv.v`'s `unglue_contr`. One or two
    batches.
- (u4) `A` on the left: the contractibility of
  `Σ (X : U l), Equiv A X`, D5's form, from (u3) by the inverse of an
  equivalence (that `Equiv A X` is a retract of `Equiv X A`), or by the
  construction redone with the Glue type's base on the other side.
  About three batches; split when reached.
- (u5) From C5's paths to its Swan identity types, in which D5's
  `isContr` and `Equiv` are translated: a path `p` is `idpair ⊥ p`, the
  converse through `idJ`; then the image of D5's `UA l` as a closed C5
  term. Two batches.
- (t) The translation of D4 and D5 into C5, its preservation of typing
  and the transfer of C5's `Consistent` to D4's and D5's contexts
  assuming univalence: planned when (u5) lands. The map's notes then
  say which part is mechanized (univalence, through C5), which rests
  on the lemma and which on the paper model (owner decision of
  2026-11-16, item 2).
