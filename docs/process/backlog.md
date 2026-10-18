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
