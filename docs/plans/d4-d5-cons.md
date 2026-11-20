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

- (u5) From C5's paths to its Swan identity types, in which D5's
  `isContr` and `Equiv` are translated. Split:
  - (u5b) The image of D5's `UA l` as a closed C5 term: D5's `Equiv`
    translated (its fibres and contractibility by identity types), and
    `Σ (X : U l)` of it contractible. Route: maps both ways between
    C5's `is_equiv` and its translation, and the extension of a partial
    proof of contractibility by identity types, as (u4) extended one by
    paths (decision of 2026-11-20, `docs/process/decisions.md`). Split:
    - (u5b2) The round trip from paths: `id_to_path (path_to_id p)`
      joined to `p` in the path type, by path induction (transport along
      the contraction of the identity's fibres, C5's `IdentityEquiv`),
      from `id_to_path` applied along `UaIdRound.v`'s `trefl_line`.
    - (u5b3) Contractibility along a retraction (paths composed by
      `com`); fibres by paths and by identity types contractible
      together, so maps both ways between C5's `is_equiv` and its
      translation.
    - (u5b4) A partial proof of contractibility by identity types
      extended, given one by paths: in `Id A x y` by `contr_line` and a
      composition along `id_round`, then at `Σ`, pointwise, and at the
      translated `isEquiv`.
    - (u5b5) `Σ (X : U l)` of the translated `Equiv (El b) (El X)`
      contractible by paths: centre `(b, id)`, its contraction
      `UaEquivSigLeft.v`'s line with its proof of `is_equiv` mapped to
      identity types and corrected at its ends by (u5b4); then, by
      `contr_to_id`, the image of `UA l`, a closed term.
- (t) The translation of D4 and D5 into C5, its preservation of typing
  and the transfer of C5's `Consistent` to D4's and D5's contexts
  assuming univalence: planned when (u5) lands. The map's notes then
  say which part is mechanized (univalence, through C5), which rests
  on the lemma and which on the paper model (owner decision of
  2026-11-16, item 2).
