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

- (i7) The assembly, the row D5-Ind, in its own system directory
  `theories/MLTTTarget_Ind/`, which imports `MLTTTarget` (decision of
  2026-11-20 in `docs/process/decisions.md`); `Families/` keeps the
  feature generic over the terms. Planned again on 2026-11-20, after (i6), by item 6 of the
  owner's decision of 2026-11-19 (`docs/process/decisions-archive.md`):
  of the D5 files the assembly needs, those whose statements a system
  owns and whose proofs only apply lemmas are converted to classes, the
  convention adopted at (p5) of `cubical-reuse.md`, with D3's copies in
  the same batches, so that D5-Ind instantiates them instead of copying
  them; files that case on D5's syntax or derivations get per-former
  cases, generic over the formers' classes, and a dispatcher in each
  system. A conversion keeps every audited statement of D3 and D5 as it
  is. The files the six cells read are D5's outside `Families/`,
  `Levels/`, `Checker/` and `Signature/`, less the examples, excluded
  middle, function extensionality and axioms files: 130 files. By a
  line comparison of non-blank lines outside comments and imports with
  the D3 file of the same path, 48 are identical to D3's (2,760 lines),
  61 keep from 28% to all of D3's lines and are not identical (10,150),
  and 21 have no D3 file (1,694: unit, booleans and sums). The
  identical files are those expected to only apply lemmas; each part
  reads its files first, and a file that cases on the syntax goes to
  the per-former form, or the reverse. Each part may split further,
  and a conversion lands before the D5-Ind file that uses it. A file
  D5-Ind would restate is listed in `scripts/near-copy-pairs.txt` with
  the `LibLogRel` file it waits on, or a boundary after a library
  attempt of at most two batches. Lines under `scripts/` go to the
  other session through a backlog line while two sessions share the
  repository.
  - (i7b) Untyped reduction: `Syntax/`'s `UntypedReductionLemmas`, a
    near-copy of D3's, and `All`, identical, whose lines go into a file
    of D5-Ind's own. The family's case: the renaming of the ι-step's
    reduct, in both directions (`oredalg_wk`, `oredalg_str`), and the
    eliminator's congruence at its scrutinee. `iota_eta` commutes with
    a renaming only at a constructor scoped over its parameters
    (`SchemaLaws.v`'s `ctor_scoped`), with as many parameters and
    arguments as it declares and a branch for it, since `fam_dflt` and
    `inst` past its terms are variables; the ι-step's premises give
    none of these, so the step takes them as premises, or the lemmas
    take the signature's scoping as a hypothesis, chosen when reached.
    The library attempts for normal forms over eliminator frames, and
    for the reduction over a system's frames and steps, saved no line
    (`scripts/near-copy-pairs.txt`). D5-Ind's
    judgments read the global signature as a class, `Notations.v`'s
    `Signature`, from their context (decision of 2026-11-20 in
    `docs/process/decisions.md`), and the ι-step reduces to
    `Families/IotaEta.v`'s `iota_eta`.
  - (i7c) The judgments, the Spec cell: `DeclarativeTyping.v`'s rules,
    D5's with the four of `Families/Rules.v`'s `FamilyRules`, over a
    signature that `Schema.v`'s check accepts; `DeclarativeInduction.v`,
    their induction, a dispatcher; `DeclarativeInstances.v`,
    `GenericTypingBundle.v` and `GenericTypingProperties.v`,
    near-copies of D3's; `GenericAll.v`, `GenericConsequences.v`,
    `GenericDeterminism.v`, `GenericTyping.v` and
    `GenericTypingRenToWk.v`, identical, with the instances of
    `LibLogRel`'s `TermFormers` classes that D5 gives in
    `GenericTyping.v`.
  - (i7d) Stab, weakening and substitution: `TypingProperties/`'s
    `WeakeningCases`, `WeakeningCasesUniv`, `ConvCtx`, `Boundary`,
    `DeclarativeBoundaries`, `SubstitutionConv` and `Stability`,
    identical to D3's; `DeclarativeProperties`, `Substitution`,
    `TypeConstructors`, `TypeUniqueness` and `WeakDeclarativeInstance`,
    near-copies; `WeakeningCasesSum` and `SubstitutionPremises`, D5's
    own. The family's cases come from `Families/RulesSubst.v`,
    `SchemaSubst.v` and `CongruenceSubst.v`.
  - (i7e) The logical relation: `LogicalRelation/Definition/`'s `Def`,
    with the family's case, and `Unit`, `Bool` and `Sum`; the laws,
    which induct on the relation (`Escape`, `Irrelevance`, `Symmetry`,
    `Transitivity`, `Weakening`, `Reduction`, `Neutral`, `Normalising`,
    `Cumulativity`, `Inversion` and their `*Cases*` files), per-former
    cases and a dispatcher; the introductions,
    `LogicalRelation/Introductions/`'s `Empty`, `Id`, `Lambda`, `Pi`,
    `Sigma`, `SigmaPair` and `Universe`, and `Conversion` and
    `NeutralCases`, identical to D3's, `Codes` and `Nat`, near-copies,
    and `Unit`, `Bool`, `Sum` and `SumElim`, D5's own. A relation `L`
    whose case asks `IndRedAdequate ... L` is accepted by Rocq's
    positivity check, but its generated principle gives no hypothesis
    for the premises nested in the record (checked on a scratch
    relation in the batch of (i4c)); D5-Ind's relation states them
    inline, as D5's `LRPi` does, or writes the principle. The case's
    laws, in `Families/LogRelInd*.v`, take as hypotheses the case's
    premises (`IndRedAdequate`) and the properties of its relations at
    related prefixes, each file's sections naming them; the dispatcher
    discharges them from the relations' own irrelevance, symmetry,
    transitivity and weakening, the declaration's check (`RetLen`,
    `RecLen`, its scoping and number of parameters) and the terms (the
    former and the constructors injective, a constructor a weak-head
    normal form and no neutral), and gets the parameters' conversion
    from `fam_ind_cong` and a conversion of the parameters to add to
    `IndRedTy`. The term on the right is related to itself at the
    swapped data, by `IndRedTmEqTop_lrefl` there.
  - (i7f) Validity, the fundamental lemma, and the Safe and Norm cells:
    `Validity/`'s `Escape`, `Expansion`, `Substitution` and `Validity`
    and its introductions `Decoding`, `Empty`, `Id`, `LiftCodes`,
    `Nat`, `Pi`, `Sigma` and `Universe`, identical to D3's;
    `Properties` and `Structural`, near-copies; `Unit`, `Bool`, `Sum`,
    `SumElim` and `CodesUnitBoolSum`, D5's own; `Fundamental/`'s
    `Definitions` and `Fundamental`, the dispatcher, near-copies, and
    `CasesSum` and `CasesUnitBool`, D5's own; `TypingProperties/`'s
    `Normalisation`, `NormalisationDefinition`, `NormalisationType` and
    `DeepNormProperties`, identical, `DeepNormDefinition` and
    `SubjectReduction`, near-copies, and `SubjectReductionSteps`, D5's
    own. The four rules' validity (`Families/ValidityTele.v`'s
    `VTyEq_Ind`, `ValidityCon.v`'s `VTmEq_Con`, `ValidityElim.v`'s
    `VTmEq_Elim`, `ValidityIota.v`'s `VTmEq_Iota`) takes as hypotheses
    what the dispatcher discharges: the formers' reducibility at
    related parameters (`sig_ind_red`'s conclusion), the declaration's
    validity at related parameters, the constructor's judgments
    (`ConJudg`), the eliminator's (`ElimJudg`) with `LogRelElim.v`'s
    `elim_rel`'s rules for Π, abstractions, β on one side
    (`LibLogRel`'s `lam_beta_wk_prop`), application and neutrals, for
    the ι-rule the rules `LogRelElimIotaEta.v`'s `eta_arg_rel` takes
    (Π's domain, a related abstraction's body, function
    extensionality, β under a weakening), and the validity of the
    motive's instance.
  - (i7g) Dec: the `Algorithmic*` files (`ConvCompleteness`,
    `DeepNormalisation`, `IntermediateData` and `AlgorithmicInstances`
    identical to D3's, the others near-copies) and `Checker/`, planned
    when (i7f) lands, with the decidable equality of terms, which
    Equations does not derive for the family forms' lists
    (`MLTTTarget_Ind/AutoSubst/Extra.v`).
  - (i7h) Cons: `TypingProperties/Consistency.v`, planned with (i7g).

Not planned: mutual and nested families, and argument types depending
on recursive arguments (the experiment's batch 3); a family's code in a
universe comes with (i7), if item 9's families need it.
