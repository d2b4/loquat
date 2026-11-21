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

- (l5) Toward a decider: D5's laws pushing a lift into a code former
  as polymorphic steps under a condition that `entails_k` decides
  (`LevelEntailComplete.v`'s `entails_k_iff`, for constraints with one
  atom on each right side; the steps are `LevelLiftSteps.v`'s
  `PLiftStep`), and the comparison of lifts of neutral codes by their
  gaps. Planned again on 2026-11-21 as the Dec cell's
  parts:
  - (l5d3) The decider's statement, the Dec cell's certificate:
    - (l5d3b) The decider. Its answer "not convertible" at lifts of
      neutral codes rests on `LevelLiftNeu.v`'s `plift_neutral_gap`
      (the gaps are equal at every assignment meeting the
      constraints), with the levels of the two sides' types; its
      level comparisons are exact by `LevelEntailSplit.v`'s
      `centails_iff`, for any constraints, `LevelLiftConv.v`'s
      `lgap_eqb`'s three among them. Planned again into parts
      when it starts: the polymorphic weak-head normalization with
      `LevelLiftSteps.v`'s steps, the conversion up to levels and
      gaps, bidirectional typing, and the completeness of each at an
      instance.
