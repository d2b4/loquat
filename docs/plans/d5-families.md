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
new case of `LibLogRel`'s Kripke logical relation with neutral terms,
in D5's form, in `Prop` with the components' relations as arguments
(decision of 2026-11-17 on the form of the family's case).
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

- (i5b) The rest of that case's laws, in the pattern of `LibLogRel`'s
  `*CasesProp` files, after those of `Families/LogRelIndBase.v` and
  the irrelevance of `Families/LogRelIndIrr.v` (the relations need
  agree only where the case's premises give them a type, at related
  prefixes shorter than their telescopes; so the constructor case
  relates its arguments in every weaker context too, as `SigRedTmEq`
  its first projections, and the declaration's constructors return as
  many indices as it has, `RetLen`, which (i7) gets from the
  declaration's check), and the symmetry of `Families/LogRelIndSym.v`
  (its hypotheses: the related lists of the index and argument
  telescopes are partial equivalences below their lengths, and the
  former and the parameters convert from left to right at related
  indices; (i7) gets the first from the relations' own symmetry and
  transitivity, the second from `fam_ind_cong`, the escape of the
  index relations and a conversion of the parameters in `IndRedTy`,
  to add there, with the telescopes' conversion under convertible
  instances), and the transitivity of `Families/LogRelIndTrans.v`
  (its hypotheses, besides symmetry's: the second type's index and
  argument relations relate the lists the first's do; an infinitary
  argument's domain relation does not depend on its right prefix, is
  reflexive on both sides and agrees with the second type's from its
  left prefix; the family's indices, and each recursive argument's,
  number as many as its index telescope, `RecLen`; the former and the
  constructors are injective, and a constructor is a weak-head normal
  form and no neutral, which `Families/LogRelIndInv.v`'s inversions
  take too; (i7) gets them from the relations' irrelevance,
  symmetry and transitivity, the declaration's check and the terms):
  weakening, of which the data and the case's premises at a weakening
  are in `Families/LogRelIndWk.v` (the index relation's weakening at
  related prefixes a hypothesis, which (i7) gets from the relation's
  weakening and irrelevance), and the term relation at weakenings
  equal as renamings in `Families/LogRelIndTmExt.v` (the case's
  relations holding there too, `TeleExt`, which (i7) gets from their
  irrelevance), and its monotonicity along a weakening in
  `Families/LogRelIndTmMon.v` (the index relation's weakening at
  related prefixes a hypothesis, as are the declaration's scoping and
  the number of its parameters, which (i7) gets from the relation's
  weakening and the declaration's check), and its move to the
  weakened data, with the case's term relation at a weakening, in
  `Families/LogRelIndTmMove.v` (the case's relations holding at
  weakenings equal as renamings, `TeleExt`); left: reflexivity from
  symmetry and transitivity, each taking the case's
  premises (`IndRedAdequate`) and the properties of its relations, at
  related prefixes, as hypotheses, as the `*CasesProp` lemmas do.
  A relation `L` whose case asks `IndRedAdequate ... L`
  is accepted by Rocq's positivity check, but its generated principle
  gives no hypothesis for the premises nested in the record (checked
  on a scratch relation in the batch of (i4c)); (i7) states them
  inline, as D5's `LRPi` does, or writes the principle.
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
