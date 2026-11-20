# Timing D5's deciders

Done 2026-11-16, in two batches of at most six. Item 6 of the owner's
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

## Batch 2: the other formers, open terms, and the quadratic factor

Families over the other formers, and open terms in a context of `n`
variables of type `ℕ`, decided as in batch 1 (scratch file against the
built tree, one run each, in seconds; `run_typing_ctx` and
`run_conv_ctx` of `Checker/DecisionExamples.v` check the context
first). Before the fix below:

| Family | Sizes | Times |
|---|---|---|
| `fst (pair … (fst (pair x 0)) … 0) ≅ 1`, `n` projections | n = 200, 400, 800, 1600, 3200 | 0.004, 0.011, 0.048, 0.141, 0.409 |
| the same with `snd` | n = 200, 400, 800, 1600, 3200 | 0.004, 0.011, 0.032, 0.114, 0.419 |
| `n` eliminations `J` at `refl ≅ 1` | n = 200, 400, 800, 1600, 3200 | 0.009, 0.023, 0.061, 0.204, 0.694 |
| `n` nested sum eliminations at `inl tt`, the rest of the term in the left branch, `≅ 1` | n = 200, 400, 800, 1600 | 0.305, 2.38, 19.0, 151 |
| typing alone of the same | n = 100, 200, 400, 800 | 0.002, 0.004, 0.008, 0.026 |
| `n` negations of `true` `≅ true` | n = 200, 400, 800, 1600, 3200 | 0.027, 0.074, 0.226, 1.04, 4.31 |
| `λ x₁ … xₙ. 0` at `El` of the code of `ℕ → … → ℕ` | n = 40, 80, 160, 320, 640 | 0.001, 0.001, 0.004, 0.026, 0.042 |
| `n` lifts of the code of `ℕ` `≅` the code of `ℕ` at level `n`, in `U n` | n = 10, 20, 40, 80, 160 | at most 0.001 |
| the same for the code of `ℕ → ℕ` | n = 10, 20, 40, 80 | at most 0.001 |
| the first of `n` variables at `ℕ` | n = 40, 80, 160, 320, 640 | at most 0.002 |
| `add x 10 ≅ x + 10`, `x` the first of `n` variables | n = 40, 80, 160, 320, 640 | 0, 0.001, 0.001, 0.002, 0.005 |
| `add x n ≅ x + n`, one variable | n = 100, 200, 400, 800, 1600 | 0.003, 0.009, 0.031, 0.104, 0.386 |

Typing is linear in every family, codes and lifts included, and the
length of the context costs nothing visible. Conversion is quadratic
wherever a term takes `n` steps to its weak-head normal form, though
in the projections and `J` each step is a fixed redex at the head, and
cubic for the sum eliminations.

**The quadratic factor.** D5's deciders of one step of reduction and
of neutrality (`ored_dec` and `whne_dec`,
`TypingProperties/NormalisationType.v`) were proved by `induction t`.
The induction principle passes the hypotheses for every subterm to
each case, and `vm_compute`, which evaluates by value, computes them
all before the case looks at the one in head position: each step cost
the size of the whole term. Weak-head normalisation of the projections
alone, by LibLogRel's `normalising_type` at the inductive decider and
at one recursing on the head argument alone, by `fix` (n = 800, 1600,
3200, 6400): 0.030, 0.110, 0.400, 1.514 against 0.008, 0.016, 0.032,
0.052, the second the time of typing the term.

The fix, landed by this batch in D5 and in D3, whose file D5's is
apart from imports: `ored_dec` and `whne_dec` recurse on the argument
in head position alone, by `fix`, with the same case analysis. After
it, in D5:

| Family | Sizes | Times |
|---|---|---|
| projections `fst` | n = 400, 800, 1600, 3200, 6400 | 0.003, 0.006, 0.013, 0.050, 0.060 |
| projections `snd` | n = 400, 800, 1600, 3200, 6400 | 0.003, 0.006, 0.013, 0.025, 0.040 |
| `J` at `refl` | n = 400, 800, 1600, 3200, 6400 | 0.009, 0.018, 0.040, 0.086, 0.156 |
| sum eliminations | n = 100, 200, 400, 800, 1600, 3200 | 0.003, 0.007, 0.034, 0.125, 0.506, 2.13 |
| negations | n = 400, 800, 1600, 3200, 6400 | 0.011, 0.036, 0.313, 1.51, out of memory (2 GB) |
| `add n n ≅ 2n` | n = 200, 400, 800, 1600, 3200 | 0.004, 0.008, 0.018, 0.033, 0.071 (batch 1: 5.04 at 3200) |
| `mul n n ≅ n²` | n = 10, 20, 40, 80 | 0.001, 0.003, 0.013, 0.047 (batch 1: 3.72 at 80) |
| `add x n ≅ x + n`, one variable | n = 200, 400, 800, 1600, 3200 | 0.002, 0.004, 0.010, 0.020, 0.048 |

Conversion by computation is now linear in the number of steps where
each redex sits at the head: `add` and the projections, and `mul`
linear in its `n²` successors. Two families stay quadratic, and both
are properties of the reduction the deciders follow, D5's small-step
reduction from the root of the term with substitution, not of the
deciders' design:

- a redex whose scrutinee is itself a redex (the negations, where `neg`
  unfolds to a boolean elimination of its argument) puts `n` steps at
  depth up to `n`: each is found by a path of that length and rebuilds
  the nodes above it, and the reduction keeps every intermediate term,
  hence the memory;
- a step that substitutes into a large body (the sum eliminations,
  whose left branch is the rest of the term) copies the body.

An environment machine would avoid both, at the price of a reduction
other than the one D5's metatheory is stated for.

## Verdict

The deciders run inside Rocq by `vm_compute`, in time polynomial in
the terms: linear for typing, linear in the number of steps for
conversion at head redexes, quadratic for nested redexes and for
substitution into large bodies. By the outcomes above, the design,
recursion on a deep normalisation rebuilt in `Type`, stays, and the
features over D5 build on it. The batch-1 quadratic factor was the
step decider's induction principle, now replaced. The result does not
show extraction, terms of a real library, or D4's axioms, nor the
other systems' deciders, which do not run (below).

## The other systems' deciders

Tested on 2026-11-20 (item 5 of the owner's decision of 2026-11-18),
as in the method above: one `vm_compute` each from a scratch file, under
a 2 GB cap and a 60 s timeout, the typing derivations a conversion
decider takes proved by `Qed`. Making these deciders run is not asked
yet; their `Defined.` comments say they are stuck.

- D1, D2, D2-W and D3: well-formedness of the empty context and of `ℕ`
  in it is decided in under 0.2 s (D2's was not run alone). Typing `0 : ℕ`, conversion
  `ℕ ≅ ℕ` and conversion `0 ≅ 0 : ℕ` each ran out of memory, or (D1's
  conversions) returned a stuck term after about 5 s: the step
  deciders and the deep normalisation recurse on opaque proofs, as
  D5's did before batch 1.
- C4: well-formedness of the empty context and of `Bool`, and inference
  of `true`, run. Typing `true : Bool` (`has_ty_dec`), equality
  `true ≡ true : Bool` (`tm_eq_dec`, and `tm_eq_dec_cof` under no
  hypotheses) and `Bool ≡ Bool` (`ty_eq_dec`) ran out of memory: the
  search over fuels is given an existence proof closed by `Qed`
  (`nbe_norm`), so the search is stuck at the first fuel at which
  normalisation gives nothing.
- C1c, C2, C2-Plain and C3: `tm_eq_dec` at `true ≡ true : Bool` ran
  out of memory, or (C2-Plain) returned a stuck term after 19 s, by the
  same search. Typing `true : Bool` runs in C3 and is stuck in C1c.

The deciders not named here were not tested, and their comments are
unchanged.
