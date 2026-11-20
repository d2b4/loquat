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
(arXiv 1611.02108v1). The image of D5's `UA l` is C5's closed term
`ua_id l` (`CartesianTarget/UaEquivIdContr.v`). Delete
this file in the batch that lands its last part; `git log --
docs/plans/d4-d5-cons.md` lists the batches that took parts from it.

- (t) The translation of D4 and D5 into C5, its preservation of typing
  and the transfer of C5's `Consistent` to D4's and D5's contexts
  assuming univalence, sending each `UA l` to `ua_id l`, in
  `theories/MLTTTarget_to_CartesianTarget/`. D5's `Id A x y` goes to
  C5's `TId A y x`, so that D5's J is C5's (decision of 2026-11-20,
  `docs/process/decisions.md`). The map's notes then say which part
  is mechanized (univalence, through C5), which rests on the lemma and
  which on the paper model (owner decision of 2026-11-16, item 2).
  Split, each part split further when reached:
  - (t3) Contexts translated, and D5's typing and conversion preserved
    at Π, Σ, ℕ, the empty type, unit, booleans, sums, the universes
    and their codes. A well-typed substitution's terms satisfy
    `Translation.v`'s `not_type`, which its commutation with
    substitution assumes: no typed term of D5 is a type former.
  - (t4) The same at identity types: `refl` as C5's `trefl`, J by C5's
    J over the singleton type, and J's computation on `refl`.
  - (t5) D5's context of axioms with each `UA l` sent to `ua_id l`,
    and its other axioms as the owner's decision of 2026-11-20 on
    D4's and D5's Cons under their axioms
    (`docs/process/decisions-archive.md`) says.
  - (t6) D4: D3's syntax into D5's, or translated into C5 alone,
    chosen when reached.
  - (t7) The transfer of C5's `Consistent` to D4's and D5's contexts,
    and the map's cells and notes.
