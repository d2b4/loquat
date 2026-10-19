(** Validity of J and of the term tIdElimComp, which proves J's
    computation rule on refl as a propositional equality.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, from
    IdElimValid to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.Validity.Introductions.Id. IdElimCompValid,
    which replaces upstream's IdElimReflValid, is written here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Universe, .Id,
    MLTTSigmaId_WeakJ.Validity.Validity, .Induction, .Irrelevance,
    .IrrelevancePER, .Properties, .Escape, .ValidityTactics,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe, .Poly, .Var, .Id,
    Stdlib.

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
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe Poly Var Id.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdElim.
Context `{GenericTypingProperties}.

  Lemma IdElimValid {Γ Γ' l A A' x x' P P' hr hr' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (VIdxx := (IdValid VΓ VA Vx Vx))
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflValid VΓ VA Vx _))
    (Vhr : [_ ||-v<l> hr ≅ hr' : _ | _ | VPhr ])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VPye := substIdElimMotive VΓ VA Vx VΓext VP Vy VId Ve) :
    [_ ||-v<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _ | _ | VPye].
  Proof.
    constructor; intros; cbn.
    instValid Vσσ'.
    pose proof (Vuu0 := liftSubst' (idElimMotiveCtxIdValid VΓ VA Vx) (liftSubst' VA Vσσ')).
    set (wfΔ' := wfc_cons _ _) in Vuu0.
    epose proof (Vuu := irrelevanceSubst _ VΓext _ wfΔ' Vuu0).
    instValid Vuu.
    eapply irrLREq; [now rewrite <-up_twice_subst|].
    (unshelve (eapply idElimCongRed; tea)); tea.
    - intros * Ry ? Re.
      epose proof (Vext := idElimMotiveScons2Red Vx VΓext Vσσ' Ry Re).
      instValid Vext; now rewrite 2!subst_upup_scons2.
    - erewrite idElimMotive_Idsubst_eq; now eapply escape.
    - erewrite idElimMotive_Idsubst_eq.
      pose (t := idElimMotiveCtxIdValid _ (symValidTy' VA) (symValidTm' Vx)).
      pose proof (Vuu1 := liftSubst' t (liftSubst' (symValidTy' VA) (symSubst _ _ _ wfΔ Vσσ'))).
      set (wfΔ'' := wfc_cons _ _) in Vuu1.
      now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuu1))).
    - erewrite idElimMotive_Idsubst_eq; now eapply escapeEq.
    - eapply irrLREq; tea; clear; now bsimpl.
  Qed.

  Lemma subst_subst_twice t a b σ :
    t[a .: b..][σ] = t[a[σ] .: (b[σ] .: σ)].
  Proof. now bsimpl. Qed.

  Lemma subst_refl A x σ : (tRefl A x)[σ] = tRefl A[σ] x[σ].
  Proof. reflexivity. Qed.

  Lemma IdElimCompValid {Γ Γ' l A A' x x' P P' hr hr'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (VIdxx := (IdValid VΓ VA Vx Vx))
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflValid VΓ VA Vx _))
    (Vhr : [_ ||-v<l> hr ≅ hr' : _ | _ | VPhr ])
    (VIc : [Γ ||-v<l> tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr
      ≅ tId P'[tRefl A' x' .: x'..] (tIdElim A' x' P' hr' x' (tRefl A' x')) hr' | VΓ]) :
    [_ ||-v<l> tIdElimComp A x P hr ≅ tIdElimComp A' x' P' hr' : _ | _ | VIc].
  Proof.
    constructor; intros; cbn.
    instValid Vσσ'.
    pose proof (Vuu0 := liftSubst' (idElimMotiveCtxIdValid VΓ VA Vx) (liftSubst' VA Vσσ')).
    set (wfΔ' := wfc_cons _ _) in Vuu0.
    epose proof (Vuu := irrelevanceSubst _ VΓext _ wfΔ' Vuu0).
    instValid Vuu.
    assert (eqI : forall P A x hr σ,
      (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)[σ] =
      tId P[up_term_term (up_term_term σ)][tRefl A[σ] x[σ] .: x[σ]..]
        (tIdElim A[σ] x[σ] P[up_term_term (up_term_term σ)] hr[σ] x[σ]
          (tRefl A[σ] x[σ])) hr[σ]).
    { intros; cbn; now rewrite <- up_twice_subst. }
    pose proof RVIc as RIc; rewrite 2!eqI in RIc.
    refine (irrLREq RIc _ (eq_sym (eqI _ _ _ _ _)) _).
    unshelve eapply idElimCompCongRed; tea.
    - intros * Ry ? Re.
      epose proof (Vext := idElimMotiveScons2Red Vx VΓext Vσσ' Ry Re).
      instValid Vext; now rewrite 2!subst_upup_scons2.
    - erewrite idElimMotive_Idsubst_eq; now eapply escape.
    - erewrite idElimMotive_Idsubst_eq.
      pose (t := idElimMotiveCtxIdValid _ (symValidTy' VA) (symValidTm' Vx)).
      pose proof (Vuu1 := liftSubst' t (liftSubst' (symValidTy' VA) (symSubst _ _ _ wfΔ Vσσ'))).
      set (wfΔ'' := wfc_cons _ _) in Vuu1.
      now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuu1))).
    - erewrite idElimMotive_Idsubst_eq; now eapply escapeEq.
    - eapply irrLREq; tea; clear; now bsimpl.
  Qed.

End IdElim.
