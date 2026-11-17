# Plan: D5-Ind, inductive families over D5

The parts of D5-Ind, item 8 of the owner's decision of 2026-11-16
(`docs/process/decisions.md`): D5 with a schema of global declarations
of parameterized and indexed inductive families, variant (A) of the
experiment `docs/experiments/inductive-families.md` (owner decision of
2026-11-17): a former `Ind d ps is`, constructors `Con d k ps xs` and
an eliminator `Elim d ps P bs is t`, typed from each declaration, the
eliminator computing on constructors judgmentally (ι). The route is
(b) of the decision of 2026-11-17 on its reuse of D5: the family is a
feature first, written generic over the terms and the judgments as
`LibLogRel`'s files are, in `theories/MLTTTarget/Families/`, and the
variant's assembly comes after it. Its technique is D5's: the family a
new case of `LibLogRel`'s Kripke logical relation with neutral terms.
Delete this file in the batch that lands its last part. Each part
leaves `make verify` green and may split further.
Landed parts: `git log -- theories/MLTTTarget/Families`.

The schema is the experiment's of batch 3 (its "Syntax.v", reproduced
in the note): a declaration has a parameter telescope, an index
telescope over it, and constructors, each a telescope of non-recursive
arguments, then recursive arguments whose domains and indices depend on
the parameters and non-recursive arguments only, then its return
indices; a declaration is checked over the signature before it. Two
changes for D5: the motive `P` is a function from the indices and an
element of the family into a universe `U l`, so the eliminator's type
and each induction hypothesis's are decoded by `El`, D5's universes
being Tarski's; and λ carries its domain, as D5's does.

- (i1) The schema, generic over the terms: the classes of the three
  forms, declarations and signatures, and the computed types: the
  recursive arguments' and the constructor's argument telescope, the
  return indices, the motive's type, the induction hypotheses'
  and the branches' types, and the right side of the ι-rule.
- (i2) The computed types under renaming and substitution: a class of
  the laws of the three forms, and each computed type commuting with a
  substitution of the context given its declaration's scoping (the
  experiment's `SchemaSubst.v`, there 230 lines); examples, the branch
  types of the natural numbers and of vectors computed to their
  expected forms.
- (i3) The rules: the formation, constructor, eliminator and ι-rules,
  with telescope judgments for the parameters, indices and arguments,
  as a class over `LibLogRel`'s generic judgments, and the rules'
  instances under weakening and substitution.
- (i4) The family's case of the logical relation, generic over the
  terms as `LogRelNat.v` and `LogRelPi.v` are: reducible family types,
  carrying the argument types' reducibility at every related prefix (as
  the experiment's `LRInd` did), and the term relation inductive, a
  constructor with related arguments or a neutral.
- (i5) That case's laws, in the pattern of `LibLogRel`'s `*CasesProp`
  files: escape, reflexivity, irrelevance, symmetry, transitivity,
  weakening, closure under reduction, and the reflection of neutrals.
- (i6) Validity of the four rules, which proves the two parts the
  experiment's verdict lists as not shown, here as the owner's
  decision of 2026-11-17 asks: the family's meaning at related
  parameters, by induction on the signature, and the motive's and
  branches' meanings from their computed types.
- (i7) The assembly, the row D5-Ind: its closed syntax with D5's
  formers and the three forms, its judgments, its logical relation
  with the family's case, and the proofs that dispatch to the cases,
  for the Spec, Stab, Safe and Norm cells; then Dec and Cons. Planned
  again when (i6) lands, by counting which of D5's files the
  deduplication ((p6) of `cubical-reuse.md`) has made generic. A
  file it would restate is listed in `scripts/near-copy-pairs.txt`
  with the `LibLogRel` file it waits on; its closed syntax, which D5's
  AutoSubst files would give as a near-copy, needs a boundary after a
  library attempt. Both lines are under `scripts/`, so while two
  sessions share the repository they go to the other session through
  a backlog line.

Not planned: mutual and nested families, and argument types depending
on recursive arguments (the experiment's batch 3); a family's code in a
universe comes with (i7), if item 9's families need it.
