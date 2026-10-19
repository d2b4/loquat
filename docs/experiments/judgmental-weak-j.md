# Judgmental against weak J

## Question

What does it cost to carry D2's metatheory through with J's
computation rule on `refl` as a propositional equality (weak J) rather
than as a judgmental one? No decision waits on the answer. It informs
the conservativity question in the section 6 notes of the
[system map](../system-map.md), whether judgmental J is conservative
over weak J, by giving both systems with the same proofs side by
side.

## Variants

- Judgmental J: `theories/MLTTSigmaId/` (D2), adapted from LogRel-Coq.
  J reduces on `refl`, and its conversion rule `TermIdElimRefl` is part
  of declarative conversion.
- Weak J: `theories/MLTTSigmaId_WeakJ/` (D2-W), D2's files without J's
  reduction and conversion rule. J is neutral whatever its last
  argument. A new neutral term `tIdElimComp A x P hr` has type
  `tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr`, with
  typing, congruence and neutral conversion rules.

Both prove Spec, Stab, Safe (subject reduction), Norm (weak-head and
deep) and Dec (decision procedures). They differ in Cons: D2 proves
consistency and canonicity from the absence of closed neutral terms;
D2-W has closed neutrals (J on `refl` at `ℕ`), so canonicity in D2's
sense fails, and consistency is proved by translating D2-W into D2
(`theories/MLTTSigmaId_WeakJ_to_MLTTSigmaId/`).

## Measures

Line counts are `wc -l` on 2026-10-19 and include each file's header.

| Part | D2 | D2-W |
| --- | --- | --- |
| Specification: `AutoSubst/`, `Syntax/`, `DeclarativeTyping.v`, `DeclarativeInstances.v`, `DeclarativeInduction.v`, `Examples.v` | 3705 | 3842 |
| Generic typing interface: `Generic*.v` | 1606 | 1605 |
| Logical relation, validity, fundamental lemma: `LogicalRelation*`, `Validity/`, `Fundamental/` | 10069 | 10075 |
| Typing properties: `TypingProperties/` | 4532 (with 172 of canonicity and consistency) | 4536 |
| Algorithmic judgments: `Algorithmic*.v` | 591 | 636 |
| Algorithmic metatheory: `Algorithmic/` | 5634 | 5797 |
| Checker: `Checker/` | 959 | 1010 |
| Consistency by translation | — | 221: `MLTTSigmaId_WeakJ_to_MLTTSigmaId/` |
| Total, with `Notations*.v` | 27400 | 27805, and 221 |

Of D2-W's 166 files, 112 are D2's but for the system's name, 53 differ
and one is new (`TypingProperties/WeakeningCasesIdComp.v`, 64 lines).
A `diff` against D2's files, renamed, removes and adds 1812 lines in
all. The largest differences are in algorithmic conversion
(`Algorithmic/ConvInvariantsSigId.v`, `ConvSymmetry.v`,
`ConvTransitivity.v`, `ConvConv.v`, `IntermediateConv.v`), in the
properties of declarative neutral conversion
(`TypingProperties/NeutralConvPER.v`, `NeutralConv.v`), and in the
cases of J in the logical relation and validity
(`LogicalRelation/Introductions/Id.v`, `Validity/Introductions/IdElim.v`,
`Fundamental/CasesId.v`).

**Proof effort.** D2 took 21 batches on 2026-10-18. D2-W took 19 on
2026-10-19, the translation among them, following D2's batches in
order; most of each was D2's files renamed, with J's cases rewritten.
No proof got stuck.

**Readability.** D2-W's rules are D2's less one conversion rule, plus
three for `tIdElimComp`. The term internalises the propositional
computation rule of weak J as it is usually stated on paper, an
inhabitant of `J A x P hr x (refl x) = hr`, as a primitive constant
rather than a derived one.

## What broke or surprised

- **The logical relation does not see J.** No file of D2-W's relation
  mentions J: reducible terms of an identity type reduce to `refl` or
  to a neutral, as in D2. J and `tIdElimComp` are reducible by
  reflection of neutrals, so their cases are shorter than D2's, which
  case on J's last argument.
- **Neutral conversion compares J's last argument by conversion.** In
  D2 the last argument of a neutral J is itself neutral, compared by
  neutral conversion. In D2-W it can be any term, `refl` included, so
  J's neutral conversion, declarative and algorithmic, compares it at
  its identity type. This change carries through every algorithmic
  conversion proof: J's cases use the induction hypothesis of each
  argument in place of D2's single inversion of J's type, and so are
  the bulk of the 1812 lines.
- **Closed neutral terms.** Canonicity, and D2's proof of consistency,
  rest on there being no closed neutral term. In D2-W J on `refl` is
  one, so consistency needed another route. The translation into D2
  sends `tIdElimComp A x P hr` to `refl` and is the first translation
  between systems in the collection.
- **Deep normal forms grow.** J's deep neutral form must also deep
  normalise its last argument, and `tIdElimComp` is a deep neutral of
  its own; the conversion decision compares all six arguments of J.
- **One more constructor.** Every `destruct` of a term by an explicit
  pattern needed one more branch, a mechanical but frequent edit.

## Verdict

Weak J costs little in LogRel-Coq's proof architecture: D2-W is about
1.5 % larger than D2, plus a translation of 221 lines for consistency,
and no proof got stuck. Its real cost is canonicity, which fails for
closed terms of `ℕ` built with J on `refl`, and a consistency proof that
goes through another system. The verdict is confident for systems that
adapt LogRel-Coq, since D2-W is the same proofs with J's cases changed;
it says nothing about conservativity itself, which needs a proof that
every D2-W type inhabited in D2 is inhabited in D2-W, and
would change if a later rung, such as D4 with univalence, made
judgmental J inconsistent or hard to model. So D3 to D5 keep D2's
judgmental J, and a rung that needs weak J can follow D2-W.
