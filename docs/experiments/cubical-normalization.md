# Cubical normalization

## Question

How should C1's Norm be proved? The map's notes say it follows
Sterling and Angiuli ("Normalization for Cubical Type Theory", LICS
2021, arXiv 2101.11479v2), whose proof is synthetic Tait computability
in a glued topos. The experiment asks two things on a small fragment of
C1, before C1b's Norm is attempted: how to encode the interval and the
face lattice for it, and whether a logical relation of the kind Loquat
already uses can carry the paper's *stabilized neutrals* (§III.D,
Definition 18, p. 8): a neutral form `a0 : ne_φ(A)`, indexed by a
"locus of instability" `φ` on which it stops being neutral, paired with
computability data on `φ`.

The decision it informs: whether C1b's Norm extends C1b's own
computability predicates (Huber-style, `CartesianPaths/Computability.v`,
written for canonicity) or needs a different relation.

## Variants

- C1b-SNe, `theories/CartesianPaths_SNe/` (new). The fragment of C1b
  without Kan composition, systems, `abort` or cofibration hypotheses:
  booleans with a non-dependent `if`, path types, path abstraction and
  application, with judgmental equality (β, η and the boundary
  equations `p 0 = a0`, `p 1 = a1` of path types). Its terms are C1b's
  syntax; its judgments are its own, since C1b's judgments carry a
  context of cofibrations and their derivations may pass through
  composition even between terms of the fragment. Proves Spec, Stab
  (dimension substitution, renaming) and Norm: every well-typed term
  is judgmentally equal to an η-long normal form, and every well-formed
  type to a normal type (`Normalization.v`).
- The comparison is with the paper's argument, not with a second
  directory: C1b itself has no Norm yet. Within C1b-SNe, reflection is
  proved in two forms, pointwise (`reflect`) and in the paper's form
  (`reflect_stabilized`), and the second is a three-line corollary of
  the first.

The interval and face lattice are C1a's (`CartesianInterval/`):
unscoped de Bruijn dimension variables, cofibrations closed under
equality, disjunction and ∀, and decidable entailment. The fragment
uses them only through `entails []` at each stage, its decision
`entails_dec` and the consistency `~ entails [] cbot`.

## Measures

Lines counted with `wc -l` on 2026-10-20.

| Part | Files | Lines |
| --- | --- | --- |
| Specification | `Typing.v` | 184 |
| Syntactic metatheory | `Stability.v`, `Inversion.v` | 309 |
| Normal forms | `NormalForms.v` | 108 |
| Computability, laws | `DimLaws.v`, `Computability.v` | 329 |
| Reflection, reification | `Reflection.v` | 160 |
| Fundamental lemma, normalization | `Normalization.v` | 155 |
| Total | | 1245 |

C1b's own canonicity argument, for comparison, is 772 lines
(`Computability.v`, `KanComputability.v`, `Fundamental.v`,
`Canonicity.v`), with Kan composition.

Proof effort: one batch. The proofs went through with few repairs; the
specification needed one change, a premise `wf_ctx Γ` on context
extension, so that the fundamental lemma has the context's hypothesis
at hand.

Readability: the typing rules are C1b's for the same formers, minus the
context of cofibrations. The normal forms are the paper's Fig. 6 and
Fig. 12 for path types, restricted to what a stage needs.

## How it works

The computability predicates are C1b's, extended from closed to open
terms: quantified over every substitution of dimensions (Huber's
stages), a term is computable at `bool` when at every stage it is
judgmentally equal to a normal form, and at a path type when every
application at every stage is computable at the line's instance. A
type is computable when its line is at every stage and its endpoints
are computable.

Normal forms are raw terms, stable only at the stage where they are
used: a neutral path application has a dimension *variable* as
argument (`p x`), so `p 0` is not one. Each stage chooses its own
normal form; the predicates never need a normal form to survive a
substitution, since they quantify over substitutions themselves.

Reflection then asks, at each stage separately, for either
computability or a neutral form (`reflect`). At a path type, the
application `p r` at a stage `δ` is computable if `p` was computable at
`δ`; otherwise `p` is neutral there, and `r` under `δ` is `0`, `1` or a
variable: at `0` and `1` the boundary equation and the computable
endpoints give computability, and at a variable `p r` is neutral. This
is the paper's reflection of path types (Fig. 6, p. 9), where `p r` is
`φ ∨ ∂r`-stabilized, with the case split on `φ ∨ ∂r` made at each stage
because, there, it is decidable: without cofibration hypotheses,
`entails []` has the disjunction property (C1a's `entails_nil_or`) and
is decidable (`entails_dec`). The paper's form, a neutral form off `φ`
and computability on `φ`, is the corollary `reflect_stabilized`, and a
variable is the case `φ = ⊥` (`reflect_var`), as in the paper's
Construction 39 (p. 12).

`if` on a scrutinee that is neutral at some stages and `true` or
`false` at others, such as `if (p x) then true else false`, is
reflected the same way: at each stage the scrutinee's normal form
decides between the branch (computable) and a neutral `if` with
normalized motive and branches.

## What broke or surprised

- Nothing in the fragment needed the paper's topos. Its Warning 17
  (p. 8) says that restricting the argument of a neutral path
  application to a variable refutes either the tininess of the
  interval or reflection; here the restriction holds stage by stage,
  and tininess serves a universe of Kan types: the paper sets aside a
  case split on the elements of the interval because the interval
  would then not be tiny, "preventing us from obtaining a universe of
  Kan types" (§I.C.3, p. 3). C1 has no universes; C4, which has them,
  is where the warning may bite.
- The predicates carry the typing of the term, because the fragment has
  no lemma that judgmental equality presupposes typing; reification at
  a path type needs it for η.
- Computability of types is needed, which C1b's canonicity did not
  have: reflecting a neutral of a path type at `0` needs the endpoint
  computable.
- No substitution of terms is needed: no judgment of the fragment binds
  a term variable, so variables are reflected, and dimension binders
  are handled by the quantification over stages. Dependent `if`, Π or
  Σ would bring term substitution back, as in LogRel-Coq.

## Verdict

C1b's Norm should extend C1b's own computability predicates to open
terms, with normal forms chosen at each stage and reflection in the
pointwise form, rather than build the paper's glued topos or a new
relation. Confidence is moderate: the fragment leaves out exactly the
parts of C1b that make cofibrations matter.

What remains open for C1b, and would change the verdict if it fails:

- Judgments under cofibration hypotheses. With a hypothesis such as
  `x = 0 ∨ x = 1`, the disjunction property fails, so a stage must be
  a substitution that satisfies the hypotheses, and a normal form under
  a disjunction is a system of normal forms. C1b already reduces a
  closed judgment under hypotheses to its instances
  (`Restriction.tm_eq_of_instances`), which suggests the shape.
- Composition at `bool` with a neutral base or tube is a new neutral
  form, unstable where `r = r'` or the tube's cofibration holds; its
  normal form needs normal forms of the tube under that cofibration,
  the paper's partial normal forms (Fig. 12, p. 22).
- Uniqueness of normal forms, and with it decision of equality, is not
  proved for the fragment.

## Outcome in C1b

C1b's Norm followed the verdict (2026-10-20, three batches,
`CartesianPaths/NormalForms.v` to `Normalization.v`). Of the open
points: composition at `bool` with a neutral base or tube is a neutral
form whose tube is a system, one branch per equation of the tube's
cofibration, each normalized at that equation's most general unifier
and brought back under it; the predicates stayed under no cofibration
hypotheses, a judgment under hypotheses reaching them through its
instances, and a later batch (`NormalTrees.v`) assembled the normal
forms of a term's instances, one per face of its hypotheses, into a
normal tree; uniqueness of normal forms is still open. The dependent `if`
brought substitution of terms back, as expected: the fundamental lemma
quantifies over substitutions whose values are computable.

## C1b-SNe's other properties

C1b-SNe later reached every property of C1b's row (2026-10-21, three
batches): Safe by Huber's typed weak-head reduction restricted to the
fragment, Cons from its normalization and decision of equality instead
of C1b's model over two points (no neutral form is typed without term
variables, and `true` and `false` have different normal forms), and
Dec by a checker after C1b's. None of them needed the stabilized
neutrals beyond what Norm and Dec already gave.
