# Injectivity under a cubical universe

Stopped 2026-10-22, inconclusive: the experiment reached its budget
before its soundness half was built. Revived 2026-10-23 by the owner,
with six batches counted from its revival, for (u4b) to (u4d) and an
updated note (backlog, 2026-10-23).

## Question

C3 inverts equalities of types syntactically (`Injectivity.v`'s
`head_eq`). In C4 the decoding `TEl a` of a code can equal a type of
any head, through `TE_El_*` and, for a neutral line of codes, through
`E_papp0` and `E_papp1`, so that inversion no longer applies. The
experiment asks whether the no-confusion and injectivity of type
formers come from a model and open computability, as LogRel-Coq and
McTT get them, or need an argument over codes. It informs C4's Norm:
the open question for its part (n2) and the design question for (n3b),
whose options (ii) and (iii) take heads from a model and from McTT's
evaluation (backlog, 2026-10-22). Owner request of 2026-10-22, relayed
by another session.

It was planned in five parts (backlog, 2026-10-22): (u1) Spec and
Stab, (u2) normalization by evaluation, (u3) completeness by a model,
(u4) soundness by computability, and with it injectivity up to
judgmental equality, Norm and Dec, and (u5) this note. (u1) to (u3)
and the first part of (u4) landed. The budget of three batches came
with rule 1 of "Evidence first, and decide what can be undone"
(`docs/process/selecting-work.md`, owner decision of 2026-10-22), after
the fourth batch, so the experiment stops here.

## Variants

One variant, `CartesianUniverses_SNe` (C4-SNe): C1b-SNe's fragment
(booleans with a non-dependent `if` and path types, without Kan
composition or cofibrations) with one Tarski universe `TU 0` of codes
of booleans and path types, over C4's syntax. Its comparison is
C1b-SNe (`CartesianPaths_SNe`), the same fragment without the universe,
whose `Inversion.v` inverts type equality by induction, since there a
type equality is a congruence.

What it proves:

- Spec and Stab: the judgments (`Typing.v`), stability under
  substitution of dimensions and renaming (`Stability.v`), and an
  example of `TEl` equating types of different heads (`Examples.v`).
- A normalization function (`Evaluation.v`): evaluation into a domain
  where a code reads as the type it decodes to (`Domain.v`), Kripke
  over substitutions of dimensions, read back by fuel.
- Completeness (`Completeness.v`): equal terms, and equal types, have
  one normal form, by a model (`Model.v`, `Fundamental.v`) of well-typed
  readings in two layers, the small types and the universe. As
  corollaries, with no inversion of type equality: `bool`, path types
  and the universe are distinct type formers (`ty_eq_bool_path`,
  `ty_eq_bool_U`, `ty_eq_path_U`), and so are the codes `cbool 0` and
  `cpath` (`tm_eq_cbool_cpath`).
- Readback is stable in its fuel above the depth of its readings
  (`Fuel.v`), the first step of soundness.

It does not prove soundness (a term equals its normal form), Norm,
Dec, or the injectivity of path types and of `TEl` up to judgmental
equality.

## Measures

Counted with `wc -l` on 2026-10-22.

- Specification: `Typing.v`, `Stability.v`, `Examples.v`, 400 lines.
- Normalization function and its laws: `Domain.v`, `DomainLaws.v`,
  `Evaluation.v`, `EvalLaws.v`, `EvalSubst.v`, 830 lines.
- Completeness: `Model.v`, `ModelRules.v`, `Fundamental.v`,
  `Completeness.v`, 663 lines, against C1b-SNe's `Model.v`,
  `ModelRules.v` and `Completeness.v`, 440 lines: about 1.5 times, for
  the universe's layer of the model and its rules.
- Fuel: `Fuel.v`, 380 lines, with no counterpart in C1b-SNe, whose
  readback recurs on the syntax of the type.
- Effort: four batches, each landing its part whole, with no
  `Admitted`; the completeness half needed no inversion of type
  equality at any point.

## What broke or surprised

- **Distinctness came free.** Once a code reads as the type it
  decodes to, the model's readings of `bool`, of a path type and of
  the universe have different heads, and completeness turns that into
  the distinctness of the type formers. No argument over codes was
  needed, and none about neutral lines of codes at their endpoints,
  which the reading of a neutral line handles by reflection.
- **Readback needs fuel, and the fuel needs a proof.** The shape of
  `TEl a` changes with the stage, so readback cannot recur on the
  syntax of the type, and recurs on fuel taken from the depth of the
  readings. `rdepth` reads the line of a path type at a contraction of
  dimensions, while readback reads it at a fresh variable; that the
  two agree took a relation of readings along renamings of dimension
  variables that evaluation preserves (`Fuel.v`). Without it no lemma
  relates the normal form of a path type to that of its line.
- **A defect that completeness could not see.** Until (u4a), the
  universe got no step of fuel, so the normal form of a variable of the
  universe was `abort`. Completeness held of it, since both sides were
  `abort`; the defect showed only when soundness was planned.
- **Injectivity up to judgmental equality waits on soundness.**
  Completeness gives equal normal forms, but turning equal normal forms
  of two path types into equal lines needs both soundness and the
  normal form of a path type in terms of its parts. The plan for
  soundness, not built: computability predicates by recursion on the
  reading of the type, stating each term's equation at the normal
  type, so that closure under equal types comes from completeness, and
  a fundamental lemma that carries the well-formedness of each typed
  term's type, since `T_papp` has no premise for its line.

## Verdict

Inconclusive. For distinctness, the evidence is complete: a model in
which codes decode by evaluation gives the no-confusion of type
formers with no argument over codes, at about 1.5 times the lines of
the same model without a universe. For injectivity up to judgmental
equality, the experiment stopped before the soundness half that would
show it; the evidence is that its parts need no inversion of type
equality, but that is a plan, not a proof. For C4's Norm, this favours
heads from a model, options (ii) and (iii) of the (n3b) question, over
option (i), heads by weak-head reduction of codes, whose boundary steps
the model never needed. A soundness proof for C4-SNe that needed an
argument over codes after all would change the verdict.

The remaining parts, (u4b) to (u4d), are in the backlog. They are no
longer this experiment, and would be selected as C4-SNe's Norm and Dec
if a decision waits on them.
