# Normalization proof technique

## Question

Is normalization of a simple system cheaper or more useful to prove by
normalization by evaluation (NbE) than by Tait's logical relation? The
answer informs how D1 to D3 prove normalization: with the logical
relation of the development they adapt, LogRel-Coq, after Abel, Öhman
and Vezzosi, or with an evaluation model, as McTT does.

## Variants

- `theories/STLC/`: call-by-value reduction, and Tait's relation on
  closed terms (`Normalization.v`): every closed typed term evaluates
  to a value.
- `theories/STLC_NbE/`: the same syntax, typing and reduction, with a
  typed βη-conversion judgment (`Conversion.v`). Normal and neutral
  forms are a syntax of their own (`Normal.v`). Terms are evaluated
  into a Kripke model whose function values take a renaming before
  their argument, and values are read back by reification
  (`Semantics.v`). A Kripke relation between terms and values proves
  the result sound (`LogicalRelation.v`, `Normalization.v`): every
  typed open term converts to an η-long β-normal form.

Both prove Spec, Stab, Safe, Norm, Cons and a sound and complete Dec.
Three of those properties state different things:

- Norm: `STLC` proves weak normalization of closed terms under
  call-by-value. `STLC_NbE` computes a normal form for every open
  typed term, convertible to it and η-long at function type. Neither
  statement implies the other.
- Cons: `STLC` proves that a closed boolean evaluates to `tru` or
  `fls`. `STLC_NbE` proves that it converts to one of them.
- Dec: both decide typing. `STLC_NbE`'s checker also returns the
  `Type`-valued derivation that evaluation needs, so `norm` is a
  function on terms.

`STLC` also proves determinism of reduction, which `STLC_NbE` does not
need. `STLC_NbE` proves stability of conversion, which `STLC` does not
have. Neither proves that normal forms are unique, the completeness
half of NbE, which would decide conversion.

## Measures

Line counts are `wc -l` on 2026-10-18 and include each file's header.

| Part | `STLC` | `STLC_NbE` |
| --- | --- | --- |
| Specification and safety | 266: `Syntax.v`, `Typing.v`, `Safety.v` | 379: `Syntax.v`, `Typing.v`, `Safety.v`, `Conversion.v` |
| Binder and stability lemmas | 176: `Substitution.v`, `Sigma.v` | 246: `Substitution.v`, `Sigma.v`, `ConvStability.v` |
| Normalization and canonicity | 283: `Determinism.v`, `Normalization.v`, `Canonicity.v` | 683: `Normal.v`, `Semantics.v`, `LogicalRelation.v`, `Normalization.v`, `Canonicity.v` |
| Checker | 129: `Checker.v` | 207: `Checker.v` |
| Total | 854 | 1515 |

Since 2026-10-19 `STLC_NbE` is an extension of `STLC`: it imports
`STLC`'s `Syntax.v`, `Typing.v`, `Safety.v`, `Substitution.v` and
`Sigma.v`, and its own `Sigma.v` keeps only the four lemmas `STLC`
lacks. The counts above are those of its earlier copies, which were
the same files but for headers and imports.

**Proof effort.** `STLC` was part of the bring-up batch. `STLC_NbE`
took four batches in one day: Spec to Safe with conversion, Norm,
Cons, and Dec. No proof got stuck. The failures were small and are
listed under the next heading; `Canonicity.v` and `Checker.v` compiled
at their first attempt.

**Readability.** The algorithm is short and reads like the papers:
`reflect`, `reify` and `eval` are one screen of `Semantics.v`, and
`norm` computes by `reflexivity` on examples. The relation is defined
by recursion on types, as Tait's is, but its function case quantifies
over renamings into larger contexts, and each lemma about it is stated
for open terms in a context.

## What broke or surprised

- **Evaluation needs derivations in `Type`.** The domain is defined by
  recursion on types, so evaluation needs each subterm's type. A
  `Prop` derivation cannot be eliminated into the domain, so
  `Semantics.v` copies the typing judgment into `Type` (`der`, with
  `mem` for variables), and `typed_der` shows that every typing
  derivation has a copy. The checker builds the copy from a term.
- **No naturality, no function extensionality.** Soundness quantifies
  over renamings in the relation, so semantic functions need not
  commute with renaming. Composing renamings inside a function value is
  definitional, and no lemma needed function extensionality.
- **No reduction relation.** Soundness uses conversion only, so the
  proof needs neither determinism nor reduction, and the conversion
  closure of the relation replaces Tait's backward closure under
  reduction.
- **Booleans without η.** A conditional on a neutral is reflected
  (`sem_ite`), so normal forms are η-long only at function type, which
  the typing of normal forms (`nf_ty`) states.
- **Mutual induction with a varying context.** The schemes for the
  mutual normal-form judgments fix the context, so each use names its
  motives by hand. `simpl` unfolded `sem_ren` inside the relation and
  `cbn [R]` was used instead. Rewriting the term of a goal whose value
  is evaluated from a derivation of that term is ill-typed, so the
  final step rewrites a hypothesis.
- **Dependent matches in the checker.** A nested pattern on the type
  inside a dependent pair does not refine the derivation's type, so the
  checker inspects synthesized types with two helpers (`as_arr`,
  `as_bool`). Completeness is existential in the derivation, so the
  casts need no uniqueness of identity proofs.

## Verdict

For a simply typed system NbE costs more: about 2.4 times Tait's lines
for normalization and canonicity, and 1.8 times in total once the
conversion judgment it decides is counted. It proves a stronger and
more useful statement, normal forms of open terms for βη-conversion,
and it gives a normalizer that runs. Only the soundness half was built.

For D1 to D3, keep the logical relation of LogRel-Coq. The typed
domain used here is defined by recursion on types, which a dependent
theory cannot do before evaluation; NbE for dependent types uses an
untyped domain, a partial evaluator proved total, and a
partial-equivalence model for completeness, as in Abel's habilitation
and McTT, and none of that was exercised here. The adaptation route
also keeps LogRel-Coq's proofs, which decide conversion with an
algorithmic judgment proved complete through the same relation.
Confidence is low to moderate, since the half that decides conversion
was not built. A completeness proof for `STLC_NbE`, or an
untyped-domain variant, that stayed small, or an adaptation of
LogRel-Coq that stalls on deciding conversion, would change the
verdict.
