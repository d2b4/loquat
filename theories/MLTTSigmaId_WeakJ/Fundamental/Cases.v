(** The cases of the fundamental lemma for D2-W for contexts,
    the universe, variables, Π types with abstraction and application,
    conversion, and the conversion rules of types and of functions.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d, its section Fundamental
    from FundConNil to FundTmEqFunEta.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties,
    MLTTSigmaId_WeakJ.Validity.ValidityTactics,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe, .Pi, .Lambda, .Eta,
    .Var, .Application, MLTTSigmaId_WeakJ.Fundamental.Definitions.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Irrelevance IrrelevancePER Properties
  ValidityTactics.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe Pi Lambda Eta Var
  Application.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Definitions.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

(** ** The cases of the proof *)

(** Each cases of the fundamental lemma is proven separately, and the final proof simply
brings them all together. *)

Section FundamentalCases.
  (** The logical relation is stated over a generic typing instance. *)
  Context `{GenericTypingProperties}.

  Lemma FundConNil : FundCon ε.
  Proof. eapply validEmpty. Qed.

  Lemma FundConCons (Γ : context) (A : term)
  (fΓ : FundCon Γ) (fA : FundTy Γ A) : FundCon (Γ,, A).
  Proof.
    destruct fA as [ VΓ VA ].
    eapply validSnoc. exact VA.
  Qed.

  Lemma FundTyU (Γ : context) (fΓ : FundCon Γ) : FundTy Γ U.
  Proof.
    now unshelve (econstructor; eapply UValid).
  Qed.

  Lemma FundTyPi (Γ : context) (F G : term)
    (fF : FundTy Γ F) (fG : FundTy (Γ,, F) G)
    : FundTy Γ (tProd F G).
  Proof.
    destruct fF as [ VΓ VF ]. destruct fG as [ VΓF VG ].
    econstructor.
    unshelve eapply (PiValid VΓ); irrValid.
  Qed.

  Lemma FundTyUniv (Γ : context) (A : term)
    (fA : FundTm Γ U A)
    : FundTy Γ A.
  Proof.
    destruct fA as [ VΓ VU RA]. econstructor.
    now eapply univValid.
  Qed.

  Lemma FundTmVar : forall (Γ : context) (n : nat) decl,
    FundCon Γ ->
    in_ctx Γ n decl -> FundTm Γ decl (tRel n).
  Proof.
    intros Γ n d FΓ hin.
    unshelve econstructor; tea.
    + pose proof (in_ctx_valid hin FΓ) as (?&?&?).
      now eapply lrefl, embValidTyOne.
    + now eapply varnValid.
  Qed.

  Lemma FundTmProd : forall (Γ : context) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A) U B -> FundTm Γ U (tProd A B).
  Proof.
    intros * [] []; econstructor.
    unshelve eapply PiValidU;
    first [now eapply UValid| now eapply univValid| irrValid | tea].
  Qed.

  Lemma FundTmLambda : forall (Γ : context) (A B t : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t -> FundTm Γ (tProd A B) (tLambda A t).
  Proof.
    intros * [] []; econstructor.
    unshelve (eapply lamValid; irrValid); irrValid.
    Unshelve. tea.
  Qed.

  Lemma FundTmApp : forall (Γ : context) (f a A B : term),
    FundTm Γ (tProd A B) f ->
    FundTm Γ A a -> FundTm Γ B[a..] (tApp f a).
  Proof.
    intros * [] []; econstructor.
    now eapply appValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmConv : forall (Γ : context) (t A B : term),
    FundTm Γ A t ->
    FundTyEq Γ A B -> FundTm Γ B t.
  Proof.
    intros * [] []; econstructor.
    irrValid.
    Unshelve. tea. irrValid.
  Qed.

  Lemma FundTyEqPiCong : forall (Γ : context) (A B C D : term),
    FundTy Γ A ->
    FundTyEq Γ A B ->
    FundTyEq (Γ,, A) C D -> FundTyEq Γ (tProd A C) (tProd B D).
  Proof.
    intros * [] [] []; econstructor.
    eapply PiValid. irrValid.
    Unshelve. all: tea; irrValid.
  Qed.

  Lemma FundTyEqRefl : forall (Γ : context) (A : term),
    FundTy Γ A -> FundTyEq Γ A A.
  Proof.
    intros * []; unshelve econstructor; tea.
  Qed.

  Lemma FundTyEqSym : forall (Γ : context) (A B : term),
    FundTyEq Γ A B -> FundTyEq Γ B A.
  Proof.
    intros * [];  unshelve econstructor; tea.
    irrValid.
  Qed.

  Lemma FundTyEqTrans : forall (Γ : context) (A B C : term),
    FundTyEq Γ A B ->
    FundTyEq Γ B C ->
    FundTyEq Γ A C.
  Proof.
    intros * [] []; unshelve econstructor; tea; irrValid.
  Qed.

  Lemma FundTyEqUniv : forall (Γ : context) (A B : term),
    FundTmEq Γ U A B -> FundTyEq Γ A B.
  Proof.
    intros * [?? VAB].
    unshelve econstructor; tea; now eapply univValid.
  Qed.

  Lemma FundTmEqBRed : forall (Γ : context) (a t A B : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t ->
    FundTm Γ A a -> FundTmEq Γ B[a..] (tApp (tLambda A t) a) t[a..].
  Proof.
    intros * [] [] []; econstructor.
    eapply betaValid; irrValid.
    Unshelve. all: cycle 2; irrValid.
  Qed.

  Lemma FundTmEqPiCong : forall (Γ : context) (A B C D : term),
    FundTm Γ U A ->
    FundTmEq Γ U A B ->
    FundTmEq (Γ,, A) U C D ->
    FundTmEq Γ U (tProd A C) (tProd B D).
  Proof.
    intros * [] [] [].
    assert (VAB : [Γ ||-v<one> A ≅ B | VΓ ]) by now unshelve (eapply univValid; irrValid).
    econstructor. eapply PiValidU; tea; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqAppCong : forall (Γ : context) (a b f g A B : term),
    FundTmEq Γ (tProd A B) f g ->
    FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (tApp f a) (tApp g b).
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

  Lemma FundTmEqLambdaCong : forall (Γ : context) (t u A A' A'' B : term),
    FundTy Γ A ->
    FundTyEq Γ A A' ->
    FundTyEq Γ A A'' ->
    FundTmEq (Γ,, A) B t u -> FundTmEq Γ (tProd A B) (tLambda A' t) (tLambda A'' u).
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

  Lemma FundTmEqFunEta : forall (Γ : context) (f A B : term),
    FundTm Γ (tProd A B) f -> FundTmEq Γ (tProd A B) (tLambda A (tApp f⟨↑⟩ (tRel 0))) f.
  Proof.
  intros * [VΓ VΠ Vf]; econstructor.
  eapply etaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΠdom.
  + now eapply validΠcod.
  Qed.

End FundamentalCases.
