# Source ledger: MLTTTarget_Ind

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTTarget_Ind

D5-Ind, D5 with a schema of global declarations of parameterized and
indexed inductive families (`docs/plans/d5-families.md`, part (i7)).
Its closed syntax is D5's with the three family forms, adapted from
D5's files, which adapt LogRel-Coq at
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT, notice in
`licenses/LogRel-Coq.txt`. The family forms' cases are written here.
The schema of families is the feature `MLTTTarget/Families/`, imported,
not copied.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTTarget_Ind/AutoSubst/Ast.v` | adapted | `MLTTTarget/AutoSubst/Ast.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstSubst.v` | adapted | `MLTTTarget/AutoSubst/AstSubst.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstExt.v` | adapted | `MLTTTarget/AutoSubst/AstExt.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstComp.v` | adapted | `MLTTTarget/AutoSubst/AstComp.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstCompSubst.v` | adapted | `MLTTTarget/AutoSubst/AstCompSubst.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstLaws.v` | adapted | `MLTTTarget/AutoSubst/AstLaws.v`, adapted from LogRel-Coq at `9ca549d`; the cases of the family forms written here |
| `MLTTTarget_Ind/AutoSubst/AstNotations.v` | adapted | `MLTTTarget/AutoSubst/AstNotations.v`, adapted from LogRel-Coq at `9ca549d`; the morphisms and `asimpl`'s rewriting steps taken from `LibLogRel/Syntax/AsimplLaws.v` since 2026-11-20, and the instances of `SubstitutionLaws` and `SubstFunctionLaws` moved here from `Extra.v` |
| `MLTTTarget_Ind/AutoSubst/Extra.v` | adapted | `MLTTTarget/AutoSubst/Extra.v`, adapted from LogRel-Coq at `9ca549d`; decidable equality and the subterm relation left out; the instances of `SubstitutionLaws` and `SubstFunctionLaws` in `AstNotations.v` since 2026-11-20 |
| `MLTTTarget_Ind/AutoSubst/FamilyInstances.v` | written | The instances of `MLTTTarget/Families/`'s classes of the three forms, of `LibLogRel`'s term formers that the schema's types read, and of the forms' laws under substitution at D5-Ind's terms |
| `MLTTTarget_Ind/Syntax/NormalForms.v` | adapted | `MLTTTarget/Syntax/NormalForms.v`, adapted from LogRel-Coq at `9ca549d`; the family's cases written here |
| `MLTTTarget_Ind/Syntax/NormalFormsCanonical.v` | adapted | `MLTTTarget/Syntax/NormalFormsCanonical.v` and `MLTTTarget/Syntax/NormalFormsRen.v`, adapted from LogRel-Coq at `9ca549d`; the family's cases written here |
| `MLTTTarget_Ind/Notations.v` | adapted | `MLTTTarget/Notations.v` and `MLTTTarget/Syntax/Context.v`, adapted from LogRel-Coq at `9ca549d`; the class of the signature written here |
| `MLTTTarget_Ind/DeclarativeTyping.v` | adapted | `MLTTTarget/DeclarativeTyping.v`, adapted from LogRel-Coq at `9ca549d`; the telescope judgments and the families' seven rules written here, after the experiment "Inductive families on a small system" (its `Typing.v`) and `MLTTTarget/Families/`'s `Rules.v` and `Congruence.v` |
| `MLTTTarget_Ind/DeclarativeInstances.v` | adapted | `MLTTTarget/DeclarativeInstances.v`, adapted from LogRel-Coq at `9ca549d`; the eliminator's neutral conversion written here |
| `MLTTTarget_Ind/DeclarativeFamilyInstances.v` | written | The instances of `MLTTTarget/Families/`'s `FamilyRules` and `FamilyCongruence` at the declarative judgments, with the telescope judgments read as the classes' `tele_ty` and `tele_conv` |
| `MLTTTarget_Ind/DeclarativeInduction.v` | adapted | `MLTTTarget/DeclarativeInduction.v`, adapted from LogRel-Coq at `9ca549d`; the telescope judgments in the scheme, the generation data of the constructors and the eliminator, and `ind_ty_inv` written here |
| `MLTTTarget_Ind/Syntax/UntypedReduction.v` | adapted | `MLTTTarget/Syntax/UntypedReduction.v`, adapted from LogRel-Coq at `9ca549d`; the family's cases written here |
| `MLTTTarget_Ind/Syntax/Weakening.v` | adapted | `MLTTTarget/Syntax/Weakening.v` and `MLTTTarget/Syntax/WeakeningSimpl.v`, adapted from LogRel-Coq at `9ca549d`; `bsimpl` by `LibLogRel/Syntax/AsimplLaws.v`'s `asimpl_with` |
| `MLTTTarget_Ind/Syntax/WeakeningLemmas.v` | adapted | `MLTTTarget/Syntax/WeakeningLemmas.v`, adapted from LogRel-Coq at `9ca549d`; the family forms' weakenings written here |
| `MLTTTarget_Ind/Syntax/UntypedReductionLemmas.v` | adapted | `MLTTTarget/Syntax/UntypedReductionLemmas.v`, adapted from LogRel-Coq at `9ca549d`; the ι-reduct's renaming, the ι-step's cases and the eliminator's congruence written here, by `Families/IotaEtaSubst.v` |
| `MLTTTarget_Ind/Syntax/All.v` | adapted | `MLTTTarget/Syntax/All.v`, adapted from LogRel-Coq at `9ca549d`, at D5-Ind's syntax files |
