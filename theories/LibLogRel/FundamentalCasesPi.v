(** The cases of the fundamental lemma for Π types, for the systems
    built from LogRel-Coq that have Σ and identity types, generic over
    the terms: the type former, abstraction, application, their
    congruences, β and η.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d, its section Fundamental
    from FundConNil to FundTmEqFunEta, its cases at Π types. Moved here
    from the copies of Fundamental/Cases.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties GenericDeterminism LogRelWhRedTy LogRelWhRedTmHelper
  LogRelInversion LogRelTransitivityConsequences WhRenLaws ValidityDef
  ValidityIrrelevancePER ValidityTactics ValidityIntroUniverse ValidityIntroPi
  ValidityIntroLambda ValidityIntroApplication ValidityIntroEta LogRelUniverse
  FundamentalDef.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws SigIdLaws BaseFormerLaws.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

Section FundamentalCasesPi.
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
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {BLaws : BaseFormerLaws (U := U) (Nat := Nat) (Zero := Zero) (Succ := Succ)
      (Empty := Empty)}
    `{!WhRenLaws isType isPosType whnf whne}
    {subst_fun : (nat -> term) -> term -> term}
    {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    {EqDecT : EqDec term}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perSubst.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

  Lemma FundTyPi (Γ : list term) (F G : term)
    (fF : FundTy Γ F) (fG : FundTy (Γ,, F) G)
    : FundTy Γ (Prod F G).
  Proof.
    destruct fF as [ VΓ VF ]. destruct fG as [ VΓF VG ].
    econstructor.
    unshelve eapply (PiValid VΓ); irrValid.
  Qed.

  Lemma FundTmProd : forall (Γ : list term) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A) U B -> FundTm Γ U (Prod A B).
  Proof.
    intros * [] []; econstructor.
    unshelve eapply PiValidU;
    first [now eapply UValid| now eapply univValid| irrValid | tea].
  Qed.

  Lemma FundTmLambda : forall (Γ : list term) (A B t : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t -> FundTm Γ (Prod A B) (Lam A t).
  Proof.
    intros * [] []; econstructor.
    unshelve (eapply lamValid; irrValid); irrValid.
    Unshelve. tea.
  Qed.

  Lemma FundTmApp : forall (Γ : list term) (f a A B : term),
    FundTm Γ (Prod A B) f ->
    FundTm Γ A a -> FundTm Γ B[a..] (App f a).
  Proof.
    intros * [] []; econstructor.
    now eapply appValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTyEqPiCong : forall (Γ : list term) (A B C D : term),
    FundTy Γ A ->
    FundTyEq Γ A B ->
    FundTyEq (Γ,, A) C D -> FundTyEq Γ (Prod A C) (Prod B D).
  Proof.
    intros * [] [] []; econstructor.
    eapply PiValid. irrValid.
    Unshelve. all: tea; irrValid.
  Qed.

  Lemma FundTmEqBRed : forall (Γ : list term) (a t A B : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t ->
    FundTm Γ A a -> FundTmEq Γ B[a..] (App (Lam A t) a) t[a..].
  Proof.
    intros * [] [] []; econstructor.
    eapply betaValid; irrValid.
    Unshelve. all: cycle 2; irrValid.
  Qed.

  Lemma FundTmEqPiCong : forall (Γ : list term) (A B C D : term),
    FundTm Γ U A ->
    FundTmEq Γ U A B ->
    FundTmEq (Γ,, A) U C D ->
    FundTmEq Γ U (Prod A C) (Prod B D).
  Proof.
    intros * [] [] [].
    assert (VAB : [Γ ||-v<one> A ≅ B | VΓ ]) by now unshelve (eapply univValid; irrValid).
    econstructor. eapply PiValidU; tea; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqAppCong : forall (Γ : list term) (a b f g A B : term),
    FundTmEq Γ (Prod A B) f g ->
    FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (App f a) (App g b).
  Proof.
    intros * [? VΠ] [?? Vab]; pose (VB := validΠcod VΠ).
    unshelve epose proof (X := appcongValid (a:=a) (b:=b) Vtu _); [irrValid|].
    cbv zeta in X.
    (** [appcongValid] gives the type [B[a..] ≅ B[b..]], so the term
        equality is moved to [B[a..]] by irrelevance. *)
    unshelve econstructor; [tea| |].
    2: eapply irrValidTm; [|exact X].
    all: irrValid.
    Unshelve. all: tea.
  Qed.

  Lemma FundTmEqLambdaCong : forall (Γ : list term) (t u A A' A'' B : term),
    FundTy Γ A ->
    FundTyEq Γ A A' ->
    FundTyEq Γ A A'' ->
    FundTmEq (Γ,, A) B t u -> FundTmEq Γ (Prod A B) (Lam A' t) (Lam A'' u).
  Proof.
    intros * [VΓ] [? VA'] [? VA''] [].
    assert (VAeq : [_ ||-v<one> A' ≅ A'' | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VB : [_ ||-v<one> B | validSnoc VΓ VAeq]) by irrValid.
    assert (Vteq : [_ ||-v<one> t ≅ u : _ | _ | VB]) by irrValid.
    pose proof (lamCongValid VAeq  VB Vteq).
    econstructor.
    eapply irrValidTm; tea; eapply PiValid; irrValid.
    Unshelve.  all: first [assumption|unshelve eapply PiValid; irrValid| irrValid].
  Qed.

  Lemma FundTmEqFunEta : forall (Γ : list term) (f A B : term),
    FundTm Γ (Prod A B) f -> FundTmEq Γ (Prod A B) (Lam A (App f⟨↑⟩ (Rel 0))) f.
  Proof.
  intros * [VΓ VΠ Vf]; econstructor.
  eapply etaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΠdom.
  + now eapply validΠcod.
  Qed.


End FundamentalCasesPi.
