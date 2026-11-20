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
  itself at the swapped data, by `IndRedTmEqTop_lrefl` there. The four
  rules' validity (`Families/ValidityTele.v`'s `VTyEq_Ind`,
  `ValidityCon.v`'s `VTmEq_Con`, `ValidityElim.v`'s `VTmEq_Elim`,
  `ValidityIota.v`'s `VTmEq_Iota`) takes as hypotheses what (i7)
  discharges: the formers' reducibility at related parameters
  (`sig_ind_red`'s conclusion), the declaration's validity at related
  parameters, the constructor's judgments (`ConJudg`), the
  eliminator's (`ElimJudg`) with `LogRelElim.v`'s `elim_rel`'s rules
  for Π, abstractions, β on one side (`LibLogRel`'s
  `lam_beta_wk_prop`), application and neutrals, for the ι-rule the
  rules `LogRelElimIotaEta.v`'s `eta_arg_rel` takes (Π's domain, a
  related abstraction's body, function extensionality, β under a
  weakening), and the validity of the motive's instance. A
  relation `L` whose case asks `IndRedAdequate ... L` is accepted by
  Rocq's positivity check, but its generated principle gives no
  hypothesis for the premises nested in the record (checked on a
  scratch relation in the batch of (i4c)); (i7) states them inline, as
  D5's `LRPi` does, or writes the principle. Planned again when (i6)
  lands (owner decision of 2026-11-19, item 6, in
  `docs/process/decisions.md`): its planning pass lists the D5 files
  the assembly needs, converts those whose statements a system owns
  and whose proofs only apply lemmas by the convention adopted at (p5)
  of `cubical-reuse.md`, classes, converting D3's copies in the same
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
