# Plan: D5-Lvl, universe-polymorphic declarations over D5-Sig

The parts of D5-Lvl, D5-Sig with declarations that bind level
variables under constraints, planned by the verdict of the experiment
`docs/experiments/level-variables.md` (2026-11-17), as the owner's
decision of 2026-11-17 directs for that outcome
(`docs/process/decisions.md`). The route is the experiment's: a
judgment holds when, at every assignment of natural numbers meeting
its constraints, its instance holds in D5-Sig, at every fitting list
of uses; D5, D5-Sig and `LibLogRel` stay unchanged. The files go in
`theories/MLTTTarget/Levels/`, and the row D5-Lvl is added to the
map's section 6 with the first part. The experiment's scratch files,
reproduced in its note, are the starting point of each part. It
takes the features slot of `selecting-work.md` once part (i6) of
`d5-families.md` and D5's `LEM l -> Resize l` are done, parts (l1)
to (l4) before (i7) (owner decision of 2026-11-18 in `decisions.md`,
which overturns the decision of 2026-11-17 to start it after item 9).
Delete this file in the batch that does its last part. Each part
leaves `make verify` green and may split further.
Done parts: `git log -- theories/MLTTTarget/Levels`.

- (l3) The signature and the judgments: declarations binding level
  variables under constraints, the map giving a use of a constant at
  levels its term (LevelTerms.v's terms have the constant former
  `pConst`), the instance of a signature at a fitting list of uses,
  a fitting list's existence and the instance's well-formedness; the
  judgments by instantiation, with a local context, the instance
  commuting with substitution in the presence of constants by
  LevelTermSubst.v's `pinst_psubst` (the experiment left it out). The
  Spec, Stab, Safe and Norm cells, each from D5-Sig's at an instance.
- (l4) A sound checker: inference and checking on fuel, types
  compared in decoded form up to levels by (l1)'s entailment, codes
  reduced by weak-head β-reduction, constants typed from their
  declarations; examples from Rocq (`up@{u v | u <= v}`, its use at a
  maximum). The bridge to Quince's terms needs this part only.
- (l5) Toward a decider: completeness of (l1)'s entailment for
  constraints with one atom on each right side, then D5's laws pushing
  a lift into a code former as polymorphic steps under a decided
  condition, and the comparison of lifts of neutral codes by their
  gaps. Its Dec cell is planned again when (l4) is done.
