# Timing D5's deciders

In progress, batch 1 of at most six, 2026-11-16. Item 6 of the owner's
decision of 2026-11-16 (decisions.md): time D5's typing and conversion
deciders by `vm_compute` inside Rocq on terms of growing size, with no
extraction.

## Question

Do D5's deciders (`MLTTTarget/Checker/Decidability.v` and
`ConvDecisionClosed.v`) run by reduction inside Rocq, and how does
their time grow with the size of the term? It informs whether the
deciders' design, a recursion on a deep-normalisation derivation that
is rebuilt in `Type` from D5's `inhabited` normalisation, scales before
more is built on it (the features over D5 of the same decision, items
5, 7, 8 and 9). Outcomes: if the deciders run in time polynomial in the
terms and their normal forms, the design stays; if they cannot be made
to run, or run in exponential time, the deciders are restated on
another design (fuel-bounded functions, as LogRel-Coq's
`theories/Checkers/Functions.v` at commit 9ca549d) before the features.

Left out: extraction to OCaml (the owner's to approve), terms of a real
library, open terms in long contexts, and the axioms of D4's context.

## Method

Closed terms of five families, decided by `vm_compute` from a scratch
file outside the repository against the built tree. A conversion
`a ≅ b : A` is tested by typing `tRefl A b` at `tId A a b`, which
holds exactly when `a` and `b` are convertible, so each conversion run
also types both sides. Each family's first call also loads the
virtual machine's code, about 0.5 s, which the times below leave out.
`Checker/DecisionExamples.v` keeps small instances of each in the
build.

## Batch 1: the deciders did not run

As landed before this batch, every decision that reaches a conversion
ran out of memory (a 2 GB cap) on `0 : ℕ`; inference alone, which
compares no types, ran. D5's deciders are `Defined`, but they recurse
on derivations that opaque proofs produce:

- the induction principle `DeepNormInduction` on deep normalisation,
  closed with `Qed`;
- the weak-head normal form in `Type` (`normalising_type`) and the
  deep normal derivation in `Type` (`DeepNormType.v`), both closed with
  `Qed`, as were the small deciders they call (`whne_dec`, `ored_dec`,
  `isPosType_dec`, `in_ctx_dec`, `inhabited_dec`);
- two casts along equations of terms proved from opaque uniqueness
  lemmas (`dneu_uniq` and the shape of a canonical form's type).

A match on an opaque proof is stuck, and the virtual machine reads the
whole stuck term back, which unfolds every transparent definition
under it: the memory blow-up. D2's deciders (`MLTTSigmaId`) fail the
same way on `0 : ℕ`; D1's, D2-W's and D3's were not run (backlog line
of 2026-11-16).

The fix, landed in D5 by this batch:

- the definitions above are `Defined`, with the comment the proof
  standard asks for;
- the casts go along `teq e`, the equation decided again by the
  derived decidable equality of terms, which reduces to `eq_refl` on
  closed terms;
- the two recursions on accessibility are guarded by Stdlib's
  `Acc_intro_generator 40`, which puts 2^40 layers of `Acc_intro` in
  front of the opaque proof. The generator needs a well-founded
  relation, not one accessible element, so each recursion runs on the
  relation restricted to its domain, `ored_n` (reduction from a
  normalising term) and `below_n` (`below` from a bounded problem),
  both well-founded with no premise.

A first guard, which wrapped a single accessibility proof in the same
doubling, made the deep normalisation exponential (`num 9` took 0.14
s, `num 12` ran out of memory): the virtual machine evaluates
arguments eagerly, so each step unfolded the whole chain of guards
built so far. The generator over a well-founded relation keeps the
chain under a function, unevaluated.

Times after the fix (scratch tree with the same changes, one run each,
in seconds):

| Family | Sizes | Times |
|---|---|---|
| `num n : ℕ` | n = 2000, 4000, 16000 | 0.007, 0.015, 0.019 |
| `add n n ≅ 2n` | n = 100, 200, 400, 800, 1600, 3200 | 0.008, 0.026, 0.134, 0.343, 1.31, 5.04 |
| `add n n ≅ 2n + 1` (false) | n = 100, 400, 1600 | 0.007, 0.123, 1.13 |
| `mul n n ≅ n²` | n = 10, 20, 40, 80 | 0.003, 0.022, 0.309, 3.72 |
| `λ x₁ … xₙ. x₁ : ℕ → … → ℕ` | n = 40, 80, 160, 320 | 0, 0.001, 0.003, 0.009 |

Typing grows linearly in the size of the term. Conversion of `add n n`
grows quadratically in `n`, though each step of the recursor is a
fixed number of reductions; the multiplication's `n²` successors cost
about `n^3.6`. The quadratic factor is not yet located: a step's
substitution copies the term built so far, and each step also rebuilds
a weak-head normal form, whose reduction is replayed from its start.

## Next

Batch 2: families over the other formers (Σ, identity types and `J`,
booleans and sums, universes, codes and lifts), open terms in a long
context, the source of the quadratic factor, and the verdict.
