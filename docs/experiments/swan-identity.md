# Swan's identity type in Cartesian cubical type theory

The experiment of the map's "Experiments" section, owner request of
2026-10-23, its scope decided the same day (decisions.md), run on the
variant C1a-Conj, 2026-11-07.

## Question

Angiuli et al. adapt Swan's identity types with judgmental J (arXiv
1808.00915v1) to Cartesian cubes (MSCS 2021, published version, §2.16,
pp. 453–455). For that section only they add four rules for
cofibrations (p. 454): interprovable cofibrations are equal, and three
that close cofibrations under conjunction, its formation, an
introduction and an elimination into any judgment. C1a's cofibrations have equality,
disjunction and ∀, but no conjunction. Can C1a's cofibrations take
those rules, keeping weakening, substitution, cut, soundness for the
cube model, and a decision of entailment complete for that model, and
at what cost to C1a's decision?

The answer selects how C5's identity type is built: by Swan's
construction as §2.16 states it if the rules fit, otherwise another
way, before C5's Spec.

## Variants

- C1a, `theories/CartesianInterval/`: entailment without conjunction,
  its stability, soundness for the cube model, and its decision,
  sound and complete.
- C1a-Conj, `theories/CartesianInterval_Conj/`: C1a's dimension terms
  and their laws, cofibrations of its own with conjunction, C1a's
  rules with the introduction and elimination of conjunction, and the
  equality of cofibrations as interprovability, the paper's one rule
  for it. It proves C1a's properties of entailment (weakening,
  substitution, cut, soundness, consistency, a decision sound and
  complete, completeness of the rules for the cube model), and of the
  equality of cofibrations: an equivalence, a congruence for each
  connective, stable under weakening and substitution, respected by
  entailment on both sides, and decidable. It does not restate C1a's
  faces, unifiers of faces or face systems, which C1b to C4 use.

The small system leaves out identity types themselves, their J and
their Kan operation, so cofibrations as parts of terms are not tested:
whether C5's normal forms of an element `(α, p)` need a canonical
cofibration, or compare cofibrations by the decision of their
equality, is open.

## Measures

Lines (`wc -l`), C1a against C1a-Conj:

| File | C1a | C1a-Conj |
| --- | --- | --- |
| `Syntax.v` | 293 (dimension terms, cofibrations, their laws) | 113 (cofibrations and their laws only) |
| `Entailment.v` | 145 | 100 (examples moved to `Examples.v`) |
| `Stability.v` | 216 (with the order on contexts, `cof_le`) | 221 (with the laws of equality, without `cof_le`) |
| `Semantics.v` | 130 | 128 |
| `Normal.v` | 149 | 173 |
| `NormalEquiv.v` | 142 | 163 |
| `Decision.v` | 202 | 244 (with the lemmas of C1a's `Unify.v` over entailment, 48 lines) |
| `Examples.v` | none | 101 |

The decision's unifier, C1a's `solve`, and its dimension-level laws
are used unchanged; only the lemmas stated over entailment are
restated. Effort: two batches, (s1) and (s2)–(s3), no proof stuck;
every proof is C1a's with a case for conjunction, or C1a's with an
equation replaced by a conjunction of equations.

The rules read as the paper's. Its elimination of conjunction
concludes any judgment from one under `φ, α, β`; here the only
judgment is entailment, so the rule concludes entailment.

## What broke or surprised

- Nothing in C1a's rules needed changing. C1a's `E_all_fresh`, that
  `∀x.(x = r ∨ α)` gives `∀x.α` for `r` without `x`, suffices: a
  disjunct `x = r ∧ β` reaches it through the elimination of
  conjunction under ∀ (`Examples.v`'s `all_fresh_and`).
- Normal forms become disjunctions of conjunctions of equations. Under
  ∀ a conjunction is dropped when an equation puts the bound variable
  equal to another term, and is kept, without its equations `x = x`,
  otherwise. C1a's special case for a disjunct `x = x` becomes the
  kept conjunction with no equation left, the true cofibration.
- The cost to the decision is the size of the goal's normal form.
  C1a's goal normalized to a list of equations no longer than the
  goal; conjunction distributes over disjunction, so a goal's normal
  form can grow exponentially in its nesting of `∧` over `∨`, as C1a's
  choices over hypotheses already do. The check of a branch reads a
  conjunction of the goal instead of one equation.
- The equality of cofibrations needs no rule of its own beyond its
  definition: the laws §2.16 uses (a judgment under `α` holds under an
  equal `β`) follow from cut, and its decision is two decisions of
  entailment.
- The two equations of cofibrations at the boundary of the identity
  type's Kan operation (p. 455) are derived from their premises
  (`Examples.v`'s `id_kan_boundary_base` and `id_kan_boundary_tube`).

## Verdict

C1a's cofibrations take the four rules of §2.16 at little cost:
entailment keeps every property C1a proves, with the same unifier, and
the equality of cofibrations is decidable. So C5's identity type is
built by Swan's construction as Angiuli et al. state it. Confidence is
high for the question as scoped, which concerns the cofibrations
alone.

Left to C5's plan, as the experiment does not test it: whether C1a
itself takes conjunction, so that C1b to C4 gain a case in every
induction on cofibrations, or C5 restates C4's syntax over C1a-Conj's
cofibrations; and how C5's normal forms read the cofibration of an
element of an identity type. The verdict would change if a fragment
with identity types found that a decision of its equality cannot
compare those cofibrations, by normal forms or by the decision of
their equality.
