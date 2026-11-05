(** Examples of the validity tactic, for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms.
    The Ltac2 tactic itself is LibLogRel.ValidityTactics.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/ValidityTactics.v at commit 9ca549d, its module
    Examples. Moved here from the copies of Validity/ValidityTacticsMore.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter and the term formers found by instance resolution; the
    instances the tactic resolves are the library's, declared locally.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetry,
    LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.PackedPER, LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.ValidityDef, LibLogRel.ValidityInduction,
    LibLogRel.ValidityIrrelevance,
    LibLogRel.ValidityIrrelevancePER, LibLogRel.PERTacticsUF,
    LibLogRel.PERTactics, LibLogRel.ValidityTactics, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.SubstitutionLaws, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WeakeningSubstLemmas,
    LibLogRel.AutoSubst, Equations, Stdlib, Ltac2 (shipped
    with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Ltac2 Require Import Ltac2 Printf.
From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetryLemmas LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity PackedPER
  LogRelTransitivityConsequences ValidityDef ValidityInduction ValidityIrrelevance
  ValidityIrrelevancePER PERTacticsUF PERTactics
  ValidityTactics.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Module Examples.
Section Examples.
Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {EqDecT : EqDec term}.


  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

Context {Γ0 Γ1 Γ2} (VΓ01 : [||-v Γ0 ≅ Γ1]) (VΓ02 : [||-v Γ0 ≅ Γ2]).

Example VΓ12 : [||-v Γ1 ≅ Γ2].
Proof.
  irrValid ().
Qed.

Context {l A B C D} (VAB : [_ ||-v<l> A ≅ B | VΓ01]) (VDC : [_ ||-v<l> C ≅ D | VΓ12]).

Example VBB2 (VΓ22 := urefl VΓ02) : [_ ||-v<l> B |VΓ22].
Proof.
  irrValid ().
Qed.

Example VAD10 (VΓ10 := symmetry VΓ01) (VCB : [_ ||-v<l> C ≅ B | VΓ12]) :
  [_ ||-v<l> A ≅ D | VΓ10].
Proof.
  irrValid ().
Qed.

Context {t u v} (Vtu : [_ ||-v<l> t ≅ u : _ | _ | VAB]) (Vvu : [_ ||-v<l> v ≅ u : _ | _ | VBB2]).

Example Vtt :  [_ ||-v<l> t ≅ t : _ | _ | VAB].
Proof.
  irrValid ().
Qed.

Example Vvt (VCB : [_ ||-v<l> C ≅ B | VΓ12]) : [_ ||-v<l> v ≅ t : _ | _ | VAD10 VCB].
Proof.
  irrValid ().
Qed.

End Examples.
End Examples.
