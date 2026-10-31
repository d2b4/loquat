# Lifting plainness from C2's Dec

The experiment of the map's "Experiments" section, owner request of
2026-10-23, run in six batches on 2026-10-31.

## Question

C2 decides equality only for plain terms, whose `if` motives have no
Glue type (decisions.md, 2026-10-23, option (c)): C2's readback loses
a motive's Glue parts, so two terms whose motives differ only in the
inverse of an equivalence read back alike. Can plainness be lifted, by
option (a) of that decision (`cteq` relates a Glue type's equivalences
as full equivalences, and readback reads a motive's Glue parts at the
faces) or by option (d) (compare `if` motives by the decision of type
equality)? The answer decides whether lifting plainness in C2 is
planned, with C3's (d6d4) and (d7) and C4's (n4) stated for all terms,
or plainness stays a boundary of the cubical branch.

Option (a) as stated cannot write a Glue type's `T` at a cofibration
with several faces, such as `∂i`, as one normal type: C2's syntax has
no systems of types, and its stages carry no cofibration hypotheses.
So the variant tried was (a′): readback into normal forms whose Glue
types carry their `T` and both parts of the equivalence as systems
over the faces, as `rbsys` writes the part of a `glue`. Option (d) was
to be tried only if (a′) failed; it was not needed.

## Variants

One directory, `theories/CartesianGlue_Plain/` (C2-Plain): C2's syntax
and its laws, with judgments of its own for booleans, the dependent
`if`, Glue types, `glue`, `unglue`, `abort` and systems, under
cofibration hypotheses. An equivalence is `qeqv f g`, two open terms,
`f` from `T` to `B` and `g` back. Its domain has both readbacks, C2's
and (a′)'s. It proves:

- stability of its judgments under stronger cofibration contexts,
  dimension substitution and renaming (`Stability.v`);
- the counterexample typed (`Examples.v`), with C2's readback giving
  its two terms one normal form and (a′)'s two (`NormExamples.v`);
- completeness of (a′)'s readback: judgmentally equal terms, and
  types, without cofibration hypotheses read back at some fuel to one
  normal form (`NbeCompleteness.v`'s `nbe_complete`, `nbe_norm`,
  `nbe_complete_ty`, `nbe_norm_ty`), from a fundamental lemma of a
  model whose Glue clause relates both open terms of the equivalences
  (`NbeFundamental.v`'s `cfundamental`).

It does not prove soundness of (a′)'s readback (a term is equal to
the normal form it reads back to) or a decision of equality.

## Measures

Lines, `wc -l`, 8,855 in all:

- Specification, 539: `Typing.v`, `Stability.v`, `Examples.v`.
- Domain, evaluation and both readbacks, 366: `Domain.v`,
  `Evaluation.v`, `NormExamples.v`.
- Laws of evaluation, 824: `FuelOrder.v`, `Fuel.v`, `ReadingLaws.v`,
  `StageLaws.v`, `EvalStage.v`.
- The completeness model and its laws, 2,250: `Computations.v`,
  `NbePer.v`, `NbeRegular.v`, `NbeClaws.v`, `NbePerGlue.v`,
  `NbePerLawsGlue.v`, `NbePerLaws.v`, `NbePerExt.v`, `NbePerShift.v`,
  `EvalRen.v`, `NbePerRen.v`, `NbeCofinal.v`.
- Reflection, reification and type readback, 1,589: `EvalSimilar.v`,
  `NbeCtx.v`, `NbeGlue.v`, `NbeGlueBool.v`, `NbeGlueGlue.v`,
  `NbeNeUnglue.v`, `NbeGlueGlueRefl.v`, `NbeReify.v`, `NbeReifyTy.v`.
- The fundamental lemma and completeness, 3,287: `NbeSim.v`,
  `NbeSubst.v`, `NbeSemJudg.v`, `NbeSemForm.v`, `NbeNeIf.v`,
  `NbeSemMotive.v`, `NbeSemIfStage.v`, `NbeSemIf.v`, `NbeSplit.v`,
  `NbeSemSplit.v`, `NbeUnglueCross.v`, `NbeSemGlueTy.v`,
  `NbeGlueEval.v`, `NbeSemUnglue.v`, `NbeSemGlue.v`, `NbeValid.v`,
  `NbeFundMotive.v`, `NbeFundamental.v`, `NbeCompleteness.v`.

C2's completeness files (`Computations.v` and its 117 `Nbe*.v` files)
count 21,733 lines, for Π, Σ, paths and Kan composition besides.

Effort: six batches, (p1) to (p6), all on 2026-10-31, within the
budget. The plan was re-split twice (decisions.md, 2026-10-31): the
laws of evaluation, left out at first, became (p3), and after (p4)
type readback was split from the fundamental lemma. No proof was left
stuck. Seven of (p6)'s files are C2's unchanged but for their imports.

## What broke or surprised

- The model needed no change after (p4). Relating `g` as C2 relates
  the function of an equivalence, after every renaming and at every
  later stage where the cofibration holds, kept the PER laws,
  extensionality, the Kripke laws and the cofinal order going through
  as C2's do.
- Extensionality went by induction on the type, along pointwise
  equality of computations, without C2's similarity of readings.
- Type readback needed readback at a type weakened past a fresh
  variable, which holds only up to a similarity of readings for
  renamings (`EvalSimilar.v`), since a reflected neutral keeps its
  type.
- `E_unglue_face` reads `f` substituted at the term, and a Glue type on
  its cofibration says nothing about `f` in the model's clause at that
  stage; validity is stated at every depth of the context
  (`NbeValid.v`) to reach it.
- C2-Plain has no binders of dimensions, so its fundamental lemma
  needs no motives over substitutions of dimensions, and C2's
  similarity of closures is needed only for `cper`, under renamings
  (`NbeSim.v`).

## Verdict

(a′) works for completeness on C2-Plain's fragment: a model relating
both parts of an equivalence keeps the fundamental lemma, and equal
terms meet in normal forms that keep a motive's Glue parts, which
C2's readback loses. Confidence is moderate. The result does not
show:

- soundness of (a′)'s readback, which needs an `NfOf.v` relating a
  term to a normal form with systems of types, nor the decision over
  such normal forms;
- Kan composition, whose case at Glue types reads the whole
  equivalence, so C2's `cteq` laws at `com` with `g` related are not
  tested;
- Π, Σ and paths, where C2's `equiv T B` is not a subterm of the Glue
  type and its relation would be written out of `T`'s and `B`'s;
- universes and codes (C4), the circle (C3) and the checker.

A plan lifting plainness in C2 by (a′) should start with soundness on
C2-Plain, the cheaper test of the open half, and then the clause of
`com` at Glue types. A failure of either would send the question back
to option (d).
