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
  related at the family by the case's term relation
  (`LogRelDeclConRed.v`'s `con_red`, given the constructor's typing and
  conversion and the parameters' conversion, which the dispatch
  discharges). Its open parts:
  - (i6d) Validity of the four rules (former, constructor, eliminator,
    ι), from the motive's and branches' types and the family's formers
    at related parameters and indices (`LogRelIndRed.v`'s
    `decl_ind_red`, over a valid declaration, and `sig_ind_red`, by
    induction on the signature). The motive's and branch types at a
    valid declaration's related parameters are `LogRelDeclTy.v`'s
    `motive_ty_valid` and `LogRelDeclConRed.v`'s
    `branch_ty_valid_con`. Its open parts:
    - (i6d3) The eliminator's reducibility: the eliminator at terms
      related at the family related at the motive's instance, by
      induction on the term relation (`IndRedTmEq`) at the data at
      `Γ`. The ι-reduct η-expands the constructor's infinitary
      recursive arguments (entry of 2026-11-19 in
      `docs/process/decisions.md`). Its open parts:
      - (i6d3c) The induction: a neutral scrutinee by the neutral case,
        a constructor by the ι-reduction and closure under expansion,
        the eliminator's typing, reduction and neutral rules
        hypotheses. Its open parts:
        - (i6d3c3) The induction on the case's term relation
          (`IndRedTmEq`, `IndPropEq`) at the data at `Γ`. Its open
          parts:
          - (i6d3c3b) The induction itself, by
            `IndRedTmEq_IndPropEq_ind`: at a constructor,
            `Families/LogRelElimCon.v`'s `elim_con_rel`, its
            ι-reductions, the η-expanded constructor's typing and
            conversion and the reflexive reduction of the constructor
            discharged by the rules, the branch's relation weakened; at
            a neutral, `Families/LogRelElimNe.v`'s `elim_ne_rel`, the
            eliminations' typings at the motive's instance and their
            neutral conversion discharged by the eliminator's typing and
            neutral congruence; along the reductions to the normal
            forms, `Families/LogRelElimRed.v`'s `elim_red_rel`, the
            eliminator's reductions discharged by its congruence rule.
    - (i6d4) Validity of the four rules over `LibLogRel`'s
      `ValidityProp.v` (`VTyEq`, `VTmEq`): under related
      substitutions, the parameters', indices' and arguments' validity
      giving lists related at the canonical relations, a valid
      declaration at the substituted parameters, (i6d3), and the
      constructor's relation (`con_red`).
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
  D5's `LRPi` does, or writes the principle. Planned again when (i6)
  lands (owner decision of 2026-11-19, item 6, in
  `docs/process/decisions.md`): its planning pass lists the D5 files
  the assembly needs, converts those whose statements a system owns
  and whose proofs only apply lemmas by the convention (p5) of
  `cubical-reuse.md` adopts, converting D3's copies in the same
  batches, and gives files that case on D5's syntax or derivations
  per-former cases and a dispatcher in each system. A file it would
  restate is listed in `scripts/near-copy-pairs.txt`
  with the `LibLogRel` file it waits on; its closed syntax, which D5's
  AutoSubst files would give as a near-copy, needs a boundary after a
  library attempt. Both lines are under `scripts/`, so while two
  sessions share the repository they go to the other session through
  a backlog line.

Not planned: mutual and nested families, and argument types depending
on recursive arguments (the experiment's batch 3); a family's code in a
universe comes with (i7), if item 9's families need it.
