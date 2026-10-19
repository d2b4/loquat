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
- 2026-10-19: D2-W's Cons is blocked on an owner decision. J on
  `refl` is a closed neutral term, so D2's argument (no closed
  neutrals) fails, and canonicity in D2's sense does not hold.
  Consistency needs a model; the nearest is a translation of D2-W into
  D2 that sends `tIdElimComp A x P hr` to `tRefl P[tRefl A x .: x..] hr`,
  which D2's computation rule for J types, and then D2's
  `consistency_closed`. That translation imports both systems, which
  the row of `MLTTSigmaId_WeakJ` in
  `docs/standards/systems-and-layers.md` does not allow. The options:
  (1) let `MLTTSigmaId_WeakJ` import `MLTTSigmaId`; (2) put the
  translation in a new directory whose row allows both; (3) prove
  consistency inside D2-W by another model. Planning moves on to
  D2-W's Dec.
