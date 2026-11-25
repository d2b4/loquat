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
      - (l5d3b2b2b) The stuck forms from typing: a typed term with no
        step, its definitions' constants unfolded by
        `LevelConstUnfold.v`'s `pdelta`, each of its lifts typed as the
        lift rule types it, and no decoding of a lift on its head spine,
        has its spine in order (`LevelLiftStuck.v`'s `pspine_ok`), so an
        instance in D5's weak-head normal form (`ptm_stuck_whnf`): an
        axiom's use has a variable as its instance (`pinst_pax`, under
        `kn`'s shift), a lift so typed of a code of a fixed level meets
        its step's conditions (`LevelLiftLeaf.v`'s `leaf_ok_typed`), and
        no eliminator's argument is a lift, a lift being typed at a
        universe at every instance. A decoding of a lift of a neutral
        code has no step by `plstep` while its instance steps (D5's
        `elLift`); the decider removes such lifts first, by
        `LevelCtxCodes.v`'s conversion of `pEl (pLift e1 e2 a)` with
        `pEl a`. A lift typed otherwise may have no step and an instance
        not in weak-head normal form (`LevelLiftLeaf.v`'s
        `plift_stuck_typed`), so the decider is for judgments whose
        lifts are typed so, and the Dec cell partial (decision of
        2026-11-21 in `docs/process/decisions.md`).
      - (l5d3b3) The conversion up to levels and gaps, on fuel, its
        soundness, and its completeness at the instances.
      - (l5d3b4) Bidirectional typing, the decisions of the uses'
        conditions and of the constraints' consistency, and the
        certificate, for judgments whose lifts are typed by the lift
        rule.
