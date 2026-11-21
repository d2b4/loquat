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
(arXiv 1611.02108v1). C5's closed term `ua_id l`
(`CartesianTarget/UaEquivIdContr.v`) inhabits D5's `UA l` with the
ends of its identity types kept, but the translation exchanges them
(below), so the image of `UA l` is `ua_id l`'s type reversed, which
part (t5) inhabits. Delete
this file in the batch that lands its last part; `git log --
docs/plans/d4-d5-cons.md` lists the batches that took parts from it.

- (t) The translation of D4 and D5 into C5, its preservation of typing
  and the transfer of C5's `Consistent` to D4's and D5's contexts
  assuming univalence, sending each `UA l` to a closed term of C5, in
  `theories/MLTTTarget_to_CartesianTarget/`. D5's `Id A x y` goes to
  C5's `TId A y x`, so that D5's J is C5's (decision of 2026-11-20,
  `docs/process/decisions.md`). The map's notes then say which part
  is mechanized (univalence, through C5), which rests on the lemma and
  which on the paper model (owner decision of 2026-11-16, item 2).
  Split, each part split further when reached:
  - (t5) D5's context of axioms with each `UA l` sent to a closed
    term of C5 of its translation, and its other axioms as the owner's
    decision of 2026-11-20 on D4's and D5's Cons under their axioms
    (`docs/process/decisions-archive.md`) says. The translation of
    `UA l` is `ua_id_typed`'s type with the ends of every identity
    type exchanged, so C5's proof is read through a symmetry of
    identity types, beside the layer with the ends kept (decision of
    2026-11-20, `docs/process/decisions.md`). Split:
    - (t5b) `id_sym` after itself joined to the identity by a path,
      and `id_sym` along a path; maps between paths and reversed
      identity types, `UaPathId.v`'s composed with `id_sym`, with
      their round trips from `UaIdRound.v`'s and `UaPathRound.v`'s;
      contractibility by paths as contractibility by reversed
      identity types, and back.
    - (t5c) The reversed fibre and `isEquiv`, the maps of
      `UaEquivId.v` and `UaFiberRound.v` at them, and the extension
      of partial proofs of `UaIdExt.v`.
    - (t5d) The reversed `Equiv` and its Σ over a universe, and the
      contraction of `UaEquivIdContr.v` at them: a closed term of type
      `tr_ty (UA l)`. Whether (t5b) to (t5d) restate their files or
      make them generic over the maps is chosen when (t5b) is built.
    - (t5e) `ua_axioms n` (decision item 1), and a C5 substitution
      from the empty context to `tr_ctx (ua_axioms n)` by (t5d)'s
      terms.
    - (t5f) T2 (decision item 3), in D5.
  - (t6) D4: D3's syntax into D5's, or translated into C5 alone,
    chosen when reached.
  - (t7) The transfer of C5's `Consistent` to D4's and D5's contexts,
    and the map's cells and notes.
