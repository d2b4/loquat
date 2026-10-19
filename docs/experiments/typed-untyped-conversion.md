# Typed against untyped conversion

## Question

Should the algorithmic conversion that a dependent type checker uses
compare terms at their types, or compare them without types? Typed
conversion carries the type and uses it for η on functions. Untyped
conversion compares terms and types alike, ignoring the context, and
for η expands the side that is not an abstraction. The answer informs
how D3 to D5 build their checkers. LogRel-Coq, which D1 adapts, has
both.

## Variants

Both variants are in `theories/MLTT/`, on the same D1 syntax and
declarative judgments. Algorithmic typing there is parametric in its
conversion, so no second directory was needed, as in LogRel-Coq.

- Typed: `AlgorithmicJudgments.v` (section Typed conversion), with
  soundness (`Algorithmic/BundledConv.v`, `ConvInvariants*.v`,
  `ConvSoundness.v`), completeness through the logical relation
  (`ConvWeakening.v` to `ConvCompleteness.v`) and a decision by
  recursion on deep normalisation (`Checker/DecisionBasics.v`,
  `ConvDecision.v`, `ConvDecisionClosed.v`). Algorithmic typing over
  it is D1's checker.
- Untyped: `UntypedConversion.v`, with soundness
  (`Algorithmic/UConvInvariants.v`, `UConvSoundness.v`), completeness
  (`UConvStrengthening.v`, `UConvCompleteness.v`), agreement with typed
  conversion between well-typed sides (`UConvInvariantsRed.v`,
  `UConvTyped.v`, `UConvClosed.v`), and algorithmic typing over it
  under the tag `ual`, with its soundness, completeness and decision
  (`UTyping.v`, `UTypingTyped.v`, `Checker/UTypingDecision.v`).

Both conversions are proved sound and complete for declarative
conversion between well-typed sides, and typing over each is sound,
complete and decidable. They differ in how: the untyped proofs of
completeness and decision go through the typed ones (below).

## Measures

Line counts are `wc -l` on 2026-10-18 and include each file's header.

| Part | Typed | Untyped |
| --- | --- | --- |
| Judgment | 98: `AlgorithmicJudgments.v`, its section Typed conversion | 150: `UntypedConversion.v`, with induction principle and examples |
| Soundness | 839: `BundledConv.v`, `ConvInvariants.v`, `ConvInvariantsElim.v`, `ConvInvariantsTerm.v`, `ConvSoundness.v` | 372: `UConvInvariants.v`, `UConvSoundness.v` |
| Completeness | 1846: `ConvWeakening.v`, `ConvProperties.v`, `ConvConv.v`, `ConvConvAlgo.v`, `ConvSymmetry.v`, `ConvTransitivity.v`, `ConvInstances.v`, `ConvNeuInstance.v`, `IntermediateConv.v`, `IntermediateInstance.v`, `ConvCompleteness.v` | 251: `UConvStrengthening.v`, `UConvCompleteness.v` |
| Agreement with the other | — | 478: `UConvInvariantsRed.v`, `UConvTyped.v`, `UConvClosed.v` |
| Decision | 383: `DecisionBasics.v`, `ConvDecision.v`, `ConvDecisionClosed.v` | none of its own |
| Typing over it | the shared typing judgments and D1's checker | 325: `UTyping.v`, `UTypingTyped.v`, `UTypingDecision.v` |

The untyped column is not a cost instead of the typed one: every
untyped part after soundness uses the typed results.

**Proof effort.** Typed conversion took six batches (judgments,
soundness, properties, symmetry and transitivity, completeness,
decision). Untyped conversion took four on 2026-10-18 (soundness,
completeness, agreement, typing with its decision). No proof got
stuck. Most untyped proofs are LogRel-Coq's, with Σ and identity types
removed.

**Readability.** The untyped rules are shorter: no context, no type,
one judgment for terms and types. They are further from the
declarative rules, though, since abstractions are compared without
their domains (`uconv_eta` relates `λ (x : ℕ). f x` to `f` whatever the
annotation), and each η rule expands only one side.

## What broke or surprised

- **Completeness rides on typed conversion.** The logical relation is
  stated over an instance of the generic typing interface, and the one
  instance whose conversion is algorithmic is bundled typed conversion.
  Untyped completeness is then an induction on typed derivations
  (`bundled_conv_uconv`). LogRel-Coq does the same, and remarks that a
  direct proof would be subtle.
- **Untyped needs strengthening, typed does not.** Typed η applies both
  sides to a fresh variable, so translating it to untyped conversion
  meets neutral comparisons of weakened terms, which must be
  strengthened back (`algo_uconv_str`).
- **Agreement needs normalisation and the typed round trip.** From
  untyped to typed conversion, terms are compared at a type that must
  first be reduced to weak-head normal form, and a neutral comparison
  becomes a conversion at another type only by going through
  soundness and completeness of typed conversion (`ne_conv_conv`).
- **Soundness reuses the typed invariants.** The untyped soundness
  proof needs new invariants only for the abstraction rules and the
  neutral eliminators, since the declarative side supplies the types
  at which the typed invariants apply.
- **Typing over untyped conversion was nearly free.** The generic
  typing invariants ask only that the conversion be sound between
  well-formed types. With the agreement, typing over either conversion
  translates to the other in well-formed contexts (`ual_al_typing`,
  `al_ual_typing`), so the decision of typing over untyped conversion
  is the typed decision carried across. LogRel-Coq instead runs a
  separate untyped checker with its own termination, completeness and
  negative-soundness proofs (`theories/Checkers/Untyped*.v`, about 1900
  lines with Σ and identity types), which was not adapted.
- **Automation.** Several upstream cases closed goals with `now`
  calling `eauto` over induction hypotheses; here they name the
  hypotheses.

## Verdict

For D3 to D5, keep typed conversion as the conversion the metatheory
is built on, as D1 does. The logical relation gives completeness for
typed conversion, and every untyped result after soundness was
obtained from the typed ones, so untyped conversion adds lines rather
than replacing them. It is worth adding to a rung only when a checker
that ignores types is wanted for its own sake, and then the route
taken here (agreement, then translating typing) is cheaper than a
separate checker.

Confidence is moderate: the evidence is one rung, and the untyped
checker was derived, not built. A completeness proof of untyped
conversion directly from the logical relation, or a universe encoding
in D3 that makes typed comparison expensive, would change the verdict.
