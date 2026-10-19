# Backlog

Dated lines for work that is blocked or stuck, and for decisions the
map leaves open. Remove a line when the work it names lands.

- 2026-10-18: the NumFuzz row needs a floating-point model. Add Flocq
  as a dependency first, following the dependency rule in
  `docs/standards/foundation-and-build.md`.
- 2026-10-18: the NumFuzz row stays blocked on an owner decision.
  Flocq's opam metadata gives its license as LGPL-3.0-or-later, and the
  allow-list in `docs/standards/licensing.md` holds only MIT. Adding it
  as a library dependency, or choosing another floating-point model,
  is for the owner to decide. Fuzz, the row before it, is finished, so
  planning moves on to section 4.
- 2026-10-19: D3's logical relation, and with it D3's Stab under
  substitution, Safe, Norm, Cons and Dec, is blocked on an owner
  decision. LogRel-Coq encodes reducibility as an inductive relation
  that carries the graph of its term equality, so the term equality of
  the universe at one level contains the reducibility of the level
  below and needs a larger Rocq universe. A relation indexed by a
  natural-number level therefore cannot be defined in `Type`: Rocq
  accepts the fixpoint but rejects every derivation of its universe
  case with a universe inconsistency (checked on a ten-line model).
  `graded-type-theory` avoids this with Agda's induction-recursion,
  which Rocq lacks. The options: (1) make D3's judgments and its
  relation `Prop`-valued and use impredicativity, as McTT does, which
  restates D3's Spec and Stab and adapts LogRel-Coq's relation to
  `Prop`; (2) adapt McTT's semantic model instead of LogRel-Coq's
  relation; (3) bound D3's hierarchy at a fixed number of levels,
  built with universe polymorphism as LogRel-Coq builds its two.
- 2026-10-19: candidate work, not blocked: deduplicate `MLTT`,
  `MLTTSigmaId` and `MLTTSigmaId_WeakJ`, which are near-copies, by
  moving the files whose statements hold unchanged in each into a
  library, as `docs/standards/systems-and-layers.md` now allows (owner
  decision of 2026-10-19). The decision allows sharing and orders no
  refactor; planning weighs this against the map's gaps, and systems
  written from now on prefer sharing where it fits.
- 2026-10-19: planning finds no gap in the map that can be started.
  With D2-W's Dec present (12070f3), every row of sections 1 to 5 and
  the rows D1, D2 and D2-W are finished, and the "Judgmental against
  weak J" experiment is written up. What remains waits on the owner:
  the NumFuzz row on a floating-point model (Flocq's license), and
  every open cell of D3, D4 and D5 on the choice of D3's logical
  relation (the lines above), since D4's and D5's stability under
  substitution, and the cells after it, need that relation. The
  deduplication of `MLTT`, `MLTTSigmaId` and `MLTTSigmaId_WeakJ` is
  the one candidate left, and it fills no cell.
