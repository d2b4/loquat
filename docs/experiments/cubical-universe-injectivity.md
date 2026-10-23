# Injectivity under a cubical universe

Concluded 2026-10-23. Stopped 2026-10-22, inconclusive, at its budget
before its soundness half was built; revived 2026-10-23 by the owner,
with six batches counted from its revival, for (u4b) to (u4d) and an
updated note (decisions.md, 2026-10-23), which it used.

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
evaluation (decisions.md, 2026-10-22). Owner request of 2026-10-22, relayed
by another session.

It was planned in five parts (backlog, 2026-10-22): (u1) Spec and
Stab, (u2) normalization by evaluation, (u3) completeness by a model,
(u4) soundness by computability, and with it injectivity up to
judgmental equality, Norm and Dec, and (u5) this note. (u1) to (u3)
and the first part of (u4) landed before the budget of three batches
of rule 1 of "Evidence first, and decide what can be undone"
(`docs/process/selecting-work.md`) stopped it; the rest of (u4), split
into (u4b) to (u4d2), landed in the six batches of its revival.
Decidability of judgmental equality, which needs a decision of
equality of C4's syntax, and a type checker were not built.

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
  (`Fuel.v`, `RenameReadings.v`), and the normal forms of path types,
  of the universe and of decodings are built from those of their parts
  (`NormLaws.v`, `NormDecode.v`).
- Soundness (`Soundness.v`): a well-typed term and a well-formed type
  equal their normal forms, by computability predicates by levels,
  indexed by the reading of the type and stated at its normal type
  (`Computability.v`, `ComputabilityLaws.v`), reflection
  (`ReflectionLines.v`, `Reflection.v`), the semantic rules
  (`CompPaths.v`, `CompRules.v`, `CompCodes.v`, `CompEnv.v`) and a
  fundamental lemma (`CompFundamental.v`), over presupposition
  (`Presupposition.v`). With completeness, two terms are equal exactly
  when their normal forms are.
- Injectivity (`Injectivity.v`): equal path types have equal lines and
  endpoints (`path_inj`), and equal decodings equal codes (`El_inj`),
  from equal normal forms, with no inversion of type equality.

It does not prove decidability of judgmental equality, which needs a
decision of equality of C4's syntax, or a type checker.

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
- Soundness, counted 2026-10-23: `Computability.v` to `Soundness.v`
  as listed above, 1871 lines, against C1b-SNe's `Computability.v`,
  `Reflection.v`, `Normalization.v` and `Decision.v`, 631 lines: about
  three times, for the readings' stages, the fuel and the universe;
  with `NormLaws.v`, `NormDecode.v` and `Presupposition.v`, 507 more,
  which C1b-SNe does not need. Injectivity: `Injectivity.v`, 99 lines.
- Effort: ten batches, four before the stop and six after the revival,
  each landing its part whole, with no `Admitted`; neither half needed
  an inversion of type equality at any point.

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
- **Injectivity needed soundness and the parts of normal forms.**
  Completeness gives equal normal forms, but turning equal normal forms
  of two path types into equal lines needs both soundness and the
  normal form of a path type in terms of its parts. For decodings, the
  one argument over codes is syntactic: the decoding of a normal code
  is injective, since a normal neutral term is not a code.
- **Stated at the normal type, the predicates lose a line.** Stating
  each term's equation at the normal type makes closure under equal
  types come from completeness, but the predicate of a path type no
  longer holds of its syntactic line, which path application needs.
  The fundamental lemma carries it instead, for each type and the
  lines of its path types, by recursion on the type's syntax, moved
  along type equality by the induction.
- **Two rules restated.** `E_path_beta` takes the typing of the body
  and `TE_El_path` the premises of `T_cpath`, equivalent rules, so
  that presupposition and the fundamental lemma need no injectivity of
  their own (decisions.md, 2026-10-23, decided under the reversible-decision
  rule).
- **The model of completeness serves soundness.** A scrutinee equal
  to `true` at one stage is `true` at every later stage by the model
  of completeness, which the soundness half reuses rather than
  recurring on the syntax at each stage.

## Verdict

Positive, for this fragment. A model in which codes decode by
evaluation gives the no-confusion of type formers, and computability
predicates stated at the normal type give soundness, whence the
injectivity of path types and of `TEl` up to judgmental equality. No
inversion of type equality and no argument over codes up to judgmental
equality was needed; the one argument over codes is the syntactic
injectivity of decoding normal codes. The cost is about three times
the lines of C1b-SNe's soundness half, and a fundamental lemma that
carries the lines of path types beside the predicates. For C4's Norm,
this favours heads from a model, options (ii) and (iii) of the (n3b)
question, over option (i), heads by weak-head reduction of codes,
whose boundary steps neither half needed. The fragment has no Kan
composition, no Glue types and no universe hierarchy; whether codes of
Glue types, whose decodings compute only at their faces, keep
injectivity free of an argument over codes is what it does not show.
