# Plan: D5-Lvl, universe-polymorphic declarations over D5-Sig

The parts of D5-Lvl, D5-Sig with declarations that bind level
variables under constraints, planned by the verdict of the experiment
`docs/experiments/level-variables.md` (2026-11-17), as the owner's
decision of 2026-11-17 directs for that outcome
(`docs/process/decisions.md`). The route is the experiment's: a
judgment holds when, at every assignment of natural numbers meeting
its constraints, its instance holds in D5-Sig, at every fitting list
of uses (with a local context, at every one containing a fitting list
that covers it: decision of 2026-11-20 in `decisions.md`); D5, D5-Sig
and `LibLogRel` stay unchanged. The files go in
`theories/MLTTTarget/Levels/`, and the row D5-Lvl is added to the
map's section 6 with the first part. The experiment's scratch files,
reproduced in its note, are the starting point of each part.
Delete this file in the batch that does its last part. Each part
leaves `make verify` green and may split further.
Done parts: `git log -- theories/MLTTTarget/Levels`.

- (l5) Toward a decider: completeness of (l1)'s entailment for
  constraints with one atom on each right side, then D5's laws pushing
  a lift into a code former as polymorphic steps under a decided
  condition, and the comparison of lifts of neutral codes by their
  gaps. Planned again on 2026-11-21 as the Dec cell's parts:
  - (l5b2) With no cycle of negative weight among the edges, an
    assignment meeting them that puts a node as high as its paths
    allow, from `LevelPathsCycles.v`'s `dist_triangle` and
    `dist_self`; then the completeness of `entails_k` for constraints
    whose right sides are single atoms.
  - (l5c) D5's laws pushing a lift into a code former, as polymorphic
    steps under a condition the entailment decides.
  - (l5d) The comparison of lifts of neutral codes by their gaps, and
    the decider's statement, the Dec cell's certificate.
