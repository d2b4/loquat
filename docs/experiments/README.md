# Experiments

An experiment compares two or more ways of doing the same thing: two
binder representations for one system, two normalization proofs, typed
against untyped conversion. Each experiment gets a note here, so that
what was learned outlasts the session that learned it.

## A note's contents

Each note is one file, `docs/experiments/<short-name>.md`, written by
the batch that lands the experiment's last variant. It has five parts:

1. **Question.** What was compared, and which decision it informs.
2. **Variants.** The directories under `theories/`, one per variant, and
   the properties each proves. The variants should prove the same
   properties, or the note says which differ.
3. **Measures.** For each variant:
   - the size of its specification, of its binder lemmas and of the rest
     of its metatheory, counted with `wc -l`, naming the files in each
     count;
   - the proof effort, where it is known: the batches or sessions taken
     and the points where a proof got stuck;
   - how readable its typing rules are, compared with the paper's
     presentation.
4. **What broke or surprised.** Lemmas one variant needed and the other
   did not, automation that failed, and places where the technique made
   the system harder to state or prove.
5. **Verdict.** Which variant to prefer for which kind of system, how
   confident the verdict is, and what evidence would change it.

## Index

- [Intrinsically typed syntax](intrinsic-typing.md): `STLC` beside
  `STLC_Intrinsic`, 2026-10-18.
- [Binder representation](binder-representation.md): `STLC` beside
  `STLC_Scoped`, 2026-10-18.
- [Normalization proof technique](normalization-technique.md): `STLC`
  beside `STLC_NbE`, 2026-10-18.
- [Typed against untyped conversion](typed-untyped-conversion.md):
  both conversions on `MLTT`, 2026-10-18.
- [Judgmental against weak J](judgmental-weak-j.md): `MLTTSigmaId`
  beside `MLTTSigmaId_WeakJ`, 2026-10-19.
- [Predicative hierarchy for D3's relation](predicative-hierarchy.md):
  five scratch models of a hierarchy of universes, 2026-10-19.
- [Cubical normalization](cubical-normalization.md): `CartesianPaths_SNe`,
  a fragment of C1b, against Sterling and Angiuli's proof, 2026-10-20.
- [Decision of equality for cubical normalization](cubical-decision.md):
  normalization by evaluation on `CartesianPaths_SNe`, 2026-10-20.
- [Consistency from Dec](consistency-from-dec.md): C1c's consistency
  from its model of closed terms and from the completeness of its
  normalization by evaluation, in `CartesianPiSigma`, 2026-10-22.
- [Injectivity under a cubical universe](cubical-universe-injectivity.md):
  `CartesianUniverses_SNe`, a fragment of C4, stopped inconclusive at
  its budget, 2026-10-22, revived by the owner and concluded,
  2026-10-23: injectivity from soundness and completeness of
  normalization by evaluation, with no argument over codes.
- [Lifting plainness from C2's Dec](lifting-plainness.md):
  `CartesianGlue_Plain`, a fragment of C2, 2026-10-31: a readback that
  keeps a motive's Glue parts is complete; its soundness is untested.
- [Soundness of (a′) on C2-Plain](plainness-soundness.md):
  `CartesianGlue_Plain`, 2026-11-01: (a′)'s readback is sound, with no
  plainness; Kan composition and the decision of equality untested.
- [Uniqueness of (a′)'s normal forms on C2-Plain](plainness-uniqueness.md):
  `CartesianGlue_Plain`, 2026-11-01: unique, Glue types included, so
  (a′) decides C2-Plain's equality; Kan composition untested.
- [Swan's identity type in Cartesian cubical type
  theory](swan-identity.md): `CartesianInterval_Conj`, C1a's
  cofibrations with conjunction, 2026-11-07: they take §2.16's three
  rules, entailment stays decidable, so C5's identity type follows
  §2.16.
- [Reuse across the cubical rungs](cubical-reuse.md): scratch copies
  of C2 to C5: (b), functors with `Parameter Inline` fields, (c),
  records passed explicitly, and (e), copies that dune generates from
  one body, all qualify on both files; the outcomes select (b), with
  fewer lines than (c), and the owner decides, 2026-11-13.
- [Route (g) on C2 and C3](cubical-reuse-route-g.md): scratch
  features and products for C2's and C3's syntax, in progress; the
  probe chose flat products with features' clauses as equations (g2)
  over wrapping constructors (g1), 2026-11-13; batch 2 built the
  substitutions and their twelve laws, each law a line per feature, at
  3% more lines than today's copies for the two rungs, and batch 3 the
  judgments, each feature's rules a class serving as rules and as
  cases, and renaming over them at 8% more words, and batch 4 split
  Glue from the base and built the base without Glue plus the circle,
  a rung no one wrote, with no feature edited, 2026-11-13.
- [Timing D5's deciders](decider-timing.md): D5's deciders made to run
  by `vm_compute`, and timed on closed and open terms; they run in
  polynomial time once the step decider recurses on the head alone,
  and the design stays, done 2026-11-16.
- [Inductive families on a small system](inductive-families.md):
  global declarations against indexed W-types, on scratch files,
  stopped inconclusive at its budget, 2026-11-16: (A)'s model, its
  properties and the fundamental lemma outside the schema done, the
  eliminator's case shown from the motive's and branches' meanings,
  the schema's four lemmas not discharged, (B) not probed.
- [Level variables for D5, by instantiation](level-variables.md):
  judgments under level constraints as D5's at every instance, on
  scratch files over D5, ended 2026-11-17 in six batches: the route
  works, Stab, Safe and Norm following from D5's and D5-Sig's at an
  instance and a sound checker taking a sound entailment of
  constraints and β-reduction of codes; a decider needs the
  entailment's completeness, open. The variant is planned in
  `../plans/d5-levels.md`.
- [Generic files on the D-ladder](generic-files-d-ladder.md): D3's
  and D5's per-system instance files as functors over module types, on
  scratch files, for part (p5) of `../plans/cubical-reuse.md`; done
  2026-11-19.
- [Univalence in C5](univalence-c5.md): `ua` typed in C5 as a path in
  the universe, batch 1 of 2, 2026-11-19; the contractibility of
  equivalences out of a code is priced in batch 2.
- [The feature pilot](feature-pilot.md): the cubical fragment of
  booleans, Π, the universes and sums built from features as classes,
  as module types and as one indexed syntax, part (p4) of
  `../plans/cubical-reuse.md`, for (p5); done 2026-11-20.

The planned experiments are listed in the "Experiments" section of
the [system map](../system-map.md).
