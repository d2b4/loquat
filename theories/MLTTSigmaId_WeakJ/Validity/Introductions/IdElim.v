(** Validity of the rules for identity types: the type former and its
    congruence, at a type level and in the universe, refl, J, and the
    term tIdElimComp, which proves J's computation rule on refl as a
    propositional equality.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d. The
    lemmas up to idElimMotiveScons2Red are generic over the terms and
    come from LibLogRel.ValidityIntroId, which this file re-exports;
    IdValidU and reflValid, headline theorems, are restated here and
    proved by the library's. IdElimValid, a headline theorem, is
    stated here and proved by LibLogRel's ValidityIntroIdElim, given J's substitution law (IdElim_subst) and
    its congruence in the relation at any proof that refl is reducible
    (idElimCongRedAny, from idElimCongRed). IdElimCompValid,
    which replaces upstream's IdElimReflValid, is written here, with
    the library's equations between substitutions (up_twice_subst,
    idElimMotive_Idsubst_eq, subst_upup_scons2).

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Id.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import IrrelevancePER.
From Loquat.LibLogRel Require Import ValidityDef ValidityInduction
  ValidityProperties.
From Loquat.LibLogRel Require Import ValidityIntroUniverse ValidityIntroIdElim.
From Loquat.LibLogRel Require Export ValidityIntroId.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma IdValidU `{GenericTypingProperties} {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VU := UValid VΓ)
    (VAU : [_ ||-v<one> A ≅ A' : U | VΓ | VU])
    (VA := univValid l VAU)
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<one> tId A x y ≅ tId A' x' y' : _ | VΓ | VU].
Proof. exact (ValidityIntroId.IdValidU VΓ VAU Vx Vy). Qed.

Lemma reflValid `{GenericTypingProperties} {Γ Γ' l A A' B x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VId : [_ ||-v<l> tId A x x ≅ B | VΓ]) :
    [_ ||-v<l> tRefl A x ≅ tRefl A' x' : _ | _ | VId].
Proof. exact (ValidityIntroId.reflValid VΓ VA Vx VId). Qed.

Section IdElim.
Context `{GenericTypingProperties}.

  (** J's substitution law and its congruence in the relation at any
      proof that refl is reducible: the hypotheses of LibLogRel's
      ValidityIntroIdElim and FundamentalCasesIdElim at this row's J. *)
  Lemma IdElim_subst A x P hr y e σ :
    (tIdElim A x P hr y e)[σ] =
      tIdElim A[σ] x[σ] P[up_term_term (up_term_term σ)] hr[σ] y[σ] e[σ].
  Proof. reflexivity. Qed.

  Lemma idElimCongRedAny : IdElimCongRedStmt.
  Proof.
    intros Γ l A A' x x' P P' hr hr' y y' e e' RA Rxx' RIAxx RP0 RP0' RPP0 RP
      Rrfl Rhrhr' Ryy' RIAxy Ree'.
    unshelve eapply idElimCongRed; tea.
    eapply irrLR; exact Rhrhr'.
  Qed.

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
    refine (ValidityIntroIdElim.IdElimValid IdElim_subst idElimCongRedAny
      VΓ VA Vx VΓext VP _ Vy VId Ve).
    irrValid.
  Qed.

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
      instValid Vext;
        now rewrite 2!(subst_upup_scons2 subst_term upRen_term_term up_term_term).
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
