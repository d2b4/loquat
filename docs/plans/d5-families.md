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
  branches' meanings from their computed types, over D5's
  Prop-valued relation (`LibLogRel`'s `*Prop.v` files, its rules as
  hypotheses), as `Families/LogRelApps.v` is, not over `LibLogRel`'s
  Type-valued one, which D5's does not instantiate. The motive's and
  branches' types are reducible at related parameters
  (`LogRelMotive.v`'s `motive_ty_red`, `LogRelBranchTy.v`'s
  `branch_ty_red`), the constructor applied to related arguments
  related at the family a hypothesis that the dispatch discharges. Its
  open parts:
  - (i6d) Validity of the four rules (former, constructor, eliminator,
    ι), from the motive's and branches' types and the family's formers
    at related parameters and indices (`LogRelIndRed.v`'s
    `decl_ind_red`, over a valid declaration, and `sig_ind_red`, by
    induction on the signature). The motive's and branch types at a
    valid declaration's related parameters are `LogRelDeclTy.v`'s
    `motive_ty_valid` and `branch_ty_valid`. Its open parts:
    - (i6d2) The constructor's reducibility: a constructor applied to
      related parameters and arguments related at the family, by the
      term relation of the family's case (`LogRelIndTm.v`'s
      `IndRedTmEqTop`), the relation `L` taking the case's term
      relation as a hypothesis; it discharges `branch_ty_valid`'s
      `conRel`. Its open part:
      - (i6d2b) At a valid declaration's related parameters, the left
        constructor at the family's left former and the case's
        relations (`DeclValid_adequate`'s), its right at the right
        ones, then `LogRelDeclTy.v`'s `tm_left`: the arguments from
        the branch's relation by `teleRel_of_left` and `teleRel_wk`;
        the return indices on the left by `LogRelTelePer.v`'s
        `tele_refl_l`, on the right (taken at the left parameters) by
        `tele_zigzag` from `retValid` at the arguments and, by
        `tele_refl_r`, at the right arguments twice; the finitary
        recursive arguments from their entry's relation by the
        irrelevance of `L` against the case's term relation; the
        infinitary ones likewise under a point; the parameters'
        conversion, the constructors' typing and conversion, and the
        case's term relation hypotheses. May split again.
    - (i6d3) The eliminator's reducibility: the eliminator at terms
      related at the family related at the motive's instance, by
      induction on the term relation (`IndRedTmEq`): a neutral
      scrutinee by the neutral case, a constructor by the ι-rule's
      reduction, the branch applied to related arguments
      (`LogRelApps.v`'s `appsTerm`) and the induction hypotheses, the
      infinitary ones under λ, and closure under expansion; the
      eliminator's reduction and neutral rules hypotheses.
    - (i6d4) Validity of the four rules over `LibLogRel`'s
      `ValidityProp.v` (`VTyEq`, `VTmEq`): under related
      substitutions, the parameters', indices' and arguments' validity
      giving lists related at the canonical relations, a valid
      declaration at the substituted parameters, and (i6d1) to (i6d3).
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
