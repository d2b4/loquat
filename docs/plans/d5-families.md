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

- (i6) Validity of the four rules, which proves the two parts the
  experiment's verdict lists as not shown, here as the owner's
  decision of 2026-11-17 asks: the family's meaning at related
  parameters, by induction on the signature, and the motive's and
  branches' meanings from their computed types. Its parts:
  - (i6b) The motive's and branches' meanings: their computed types
    (`motive_ty`, `branch_ty`, `ih_tele`) reducible at related
    parameters, so that `Families/LogRelApps.v`'s `appsTerm`, with
    its `PisRel_apps`, applies them to related indices, constructor
    arguments and induction hypotheses. By its `ProdsRed_red`, at the
    instantiations of the parameters (`motive_ty_subst`,
    `branch_ty_subst`), in parts, in order. All of (i6) is over D5's
    Prop-valued relation (`LibLogRel`'s `*Prop.v` files, its rules as
    hypotheses), as `LogRelApps.v` is, not over `LibLogRel`'s
    Type-valued one, which D5's does not instantiate:
    - (i6b3) The branches' types and the induction hypotheses'
      telescope at related parameters and motives, in parts:
      - (i6b3b) The branch type as an instance: `branch_ty d D ps P k c`
        the iterated Π-type of one telescope over the motive and the
        parameters, `P :: ps` (the argument telescope, then the
        induction hypotheses'), and its entries and codomain
        instantiated at a prefix: an argument's type, a recursive
        argument's family at its indices, an induction hypothesis's
        and the result's `motive_at`.
      - (i6b3c) The branch types at related parameters and motives
        reducibly convertible, by `LogRelMotive.v`'s `tele_red` at
        `P :: ps`, its entries' reducibility from the family's case's
        premises (`argRed`, `domRed`, `finIdxRel`, `infIdxRel`), the
        family's formers at related indices, and
        `LogRelMotiveApp.v`'s `motive_app_red` for the induction
        hypotheses and the codomain, the constructor applied to
        related arguments related at the family a hypothesis.
  - (i6c) The family's meaning at related parameters, by induction on
    the signature: the former's reducibility from the case's premises
    (`IndRedAdequate`) at the declaration's telescopes.
  - (i6d) Validity of the four rules (former, constructor, eliminator,
    ι), from (i6b) and (i6c).
- (i7) The assembly, the row D5-Ind: its closed syntax with D5's
  formers and the three forms, its judgments, its logical relation
  with the family's case, and the proofs that dispatch to the cases,
  for the Spec, Stab, Safe and Norm cells; then Dec and Cons. The
  case's laws, in `Families/LogRelInd*.v`, take as hypotheses the
  case's premises (`IndRedAdequate`) and the properties of its
  relations at related prefixes, each file's sections naming them; the
  proofs that dispatch to the case discharge them from the relations'
  own irrelevance, symmetry, transitivity and weakening, the
  declaration's check (`RetLen`, `RecLen`, its scoping and number of
  parameters) and the terms (the former and the constructors injective,
  a constructor a weak-head normal form and no neutral), and get the
  parameters' conversion from `fam_ind_cong` and a conversion of the
  parameters to add to `IndRedTy`. The term on the right is related to
  itself at the swapped data, by `IndRedTmEqTop_lrefl` there. A
  relation `L` whose case asks `IndRedAdequate ... L` is accepted by
  Rocq's positivity check, but its generated principle gives no
  hypothesis for the premises nested in the record (checked on a
  scratch relation in the batch of (i4c)); (i7) states them inline, as
  D5's `LRPi` does, or writes the principle. Planned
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
