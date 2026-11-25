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
      `lgap_eqb`'s three among them. Its terms are compared in the
      forms `LevelLiftNorm.v`'s `plwhnf` reaches, at a fuel
      `ptm_plwhnf` and `pty_plwhnf` say exists.
      - (l5d3b2b2c) The stuck forms of a well-formed type, as
        `LevelLiftStuckTyped.v`'s `ptm_stuck_typed_whnf` gives them for
        a typed term, its decoding's code typed by D5's generation of
        types; and the forms the decider compares brought within
        `pspine_hyp`: a lift under a decoding removed by
        `LevelCtxCodes.v`'s `pconv_el_lift` (D5's `elLift` steps it at
        the instance, `plstep` does not), and a lift as an
        eliminator's argument whose gap the constraints make zero
        removed by a conversion of a lift at equal levels with its
        code, to be stated. A lift typed otherwise than by the lift
        rule may have no step and an instance not in weak-head normal
        form (`LevelLiftLeaf.v`'s `plift_stuck_typed`), so the decider
        is for judgments whose lifts are typed so, and the Dec cell
        partial (decision of 2026-11-21 in
        `docs/process/decisions.md`).
      - (l5d3b3) The conversion up to levels and gaps, on fuel, its
        soundness, and its completeness at the instances.
      - (l5d3b4) Bidirectional typing, the decisions of the uses'
        conditions and of the constraints' consistency, and the
        certificate, for judgments whose lifts are typed by the lift
        rule.
