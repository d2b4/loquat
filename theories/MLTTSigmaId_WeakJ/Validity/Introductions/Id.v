(** Validity of the rules for identity types: the type former and its
    congruence, at a type level and in the universe, refl, and the
    lemmas on the motive of J.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, up to
    idElimMotiveScons2Red; the rest of that file is in
    MLTTSigmaId_WeakJ.Validity.Introductions.IdElim.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Universe, .Id,
    MLTTSigmaId_WeakJ.Validity.Validity, .Induction, .Irrelevance,
    .IrrelevancePER, .Properties, .Escape, .ValidityTactics,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe, .Poly, .Var, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Universe Id.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe Poly Var.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Id.
Context `{GenericTypingProperties}.

  Lemma IdValid {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ].
  Proof.
    constructor; intros; instValid vσσ'; now eapply (IdRed (Id := tId)).
  Qed.

  Lemma IdValidU {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VU := UValid VΓ)
    (VAU : [_ ||-v<one> A ≅ A' : U | VΓ | VU])
    (VA := univValid l VAU)
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<one> tId A x y ≅ tId A' x' y' : _ | VΓ | VU].
  Proof.
    constructor; intros; instValid Vσσ'.
    unshelve eapply (IdCongRedU (Id := tId)); refold; tea.
    1: now eapply univValid.
    1,2: now eapply irrLR.
  Qed.

  Lemma reflValid {Γ Γ' l A A' B x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VId : [_ ||-v<l> tId A x x ≅ B | VΓ]) :
    [_ ||-v<l> tRefl A x ≅ tRefl A' x' : _ | _ | VId].
  Proof.
    constructor; intros; instValid Vσσ'; escape.
    now eapply (reflCongRed0 (Id := tId) (Refl := tRefl)).
  Qed.


  Lemma subst_scons2 (P e y : term) (σ : nat -> term) : P[e .: y..][σ] = P [e[σ] .: (y[σ] .: σ)].
  Proof. now asimpl. Qed.

  Lemma subst_upup_scons2 (P e y : term) (σ : nat -> term) : P[up_term_term (up_term_term σ)][e .: y..] = P [e .: (y .: σ)].
  Proof. now asimpl. Qed.


  Lemma idElimMotiveCtxIdValid {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ' ])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    [Γ,, A ||-v< l > tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅ tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) | validSnoc VΓ VA].
  Proof.
    unshelve eapply IdValid.
    3: eapply var0Valid.
    erewrite wk1_irr; now eapply wk1ValidTm.
  Qed.


  Definition idElimMotiveCtxEqStmt Γ Γ' A A' x x' :=
    [||-v (Γ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) ≅ (Γ',, A' ,, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0))].

  Lemma idElimMotiveCtxEq {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vxx' : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    idElimMotiveCtxEqStmt Γ Γ' A A' x x'.
  Proof.
    now eapply validSnoc, idElimMotiveCtxIdValid.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)


  Lemma idElimMotiveScons2Valid {Γ Γ' l A A' x x' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    Δ (wfΔ: [ |-[ ta ] Δ]) {σ σ'} (Vσσ': [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ]) :
      [VΓext | Δ ||-v (e[σ] .: (y[σ] .: σ)) ≅ (e'[σ'] .: (y'[σ'] .: σ')) : _ | wfΔ].
  Proof.
    epose (Vσy := consValidSubst Vσσ' Vy).
    unshelve epose (consSubst _ _ Vσy (idElimMotiveCtxIdValid VΓ VA Vx) _).
    4: now eapply irrelevanceSubst.
    instValid Vσσ'; eapply irrLREq; tea; now bsimpl.
  Qed.

  Lemma substIdElimMotive {Γ Γ' l A A' x x' P P' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId]) :
    [_ ||-v<l> P[e .: y ..] ≅ P'[e' .: y' ..] | VΓ].
  Proof.
    constructor; intros.
    rewrite 2!subst_scons2; eapply validTyExt; tea.
    now eapply idElimMotiveScons2Valid.
  Qed.

  Lemma up_twice_subst t a b σ :
    t[up_term_term (up_term_term σ)][a[σ] .: b[σ]..] =
    t[a .: b..][σ].
  Proof. now bsimpl. Qed.

  Lemma idElimMotive_Idsubst_eq {Γ Δ A x σ} :
    tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) = (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[up_term_term σ].
  Proof. now bsimpl. Qed.

  Lemma idElimMotiveScons2Red {Γ Γ' l A A' x x' y y' e e'}
    {VΓ : [||-v Γ ≅ Γ']}
    {VA : [_ ||-v<l> A ≅ A' | VΓ]}
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    {Δ} {wfΔ : [|-Δ]}
    {σ σ'} (Vσσ' : [_ ||-v σ ≅ σ' : _ | VΓ | wfΔ])
    {RVA : [Δ ||-<l> A[σ] ≅ A'[σ']]}
    (Ry : [ RVA |  _ ||- y ≅ y' : _])
    {RId : [Δ ||-<l> tId A[σ] x[σ] y ≅ tId A'[σ'] x'[σ'] y']}
    (Re : [RId | _ ||- e ≅ e' : _]) :
      [VΓext | Δ ||-v (e .: (y .: σ)) ≅ (e' .: (y' .: σ')) : _ | wfΔ].
  Proof.
    pose proof (invValiditySnoc VΓext) as (?&VΓA& VIdA &->).
    pose proof (invValiditySnoc VΓA) as (?&?& ? &->).
    unshelve eapply consSubst.
    1: unshelve eapply consSubst; [now eapply irrelevanceSubst|now eapply irrLR].
    eapply irrLREqCum; tea; now bsimpl.
  Qed.

End Id.
