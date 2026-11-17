(** Validity of J and of its computation rule on refl.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, from
    IdElimValid to the end; the lemmas before it are in
    MLTTSigmaId.Validity.Introductions.Id. IdElimValid, a headline
    theorem, is stated here and proved by LibLogRel's
    ValidityIntroIdElim, given J's substitution law (IdElim_subst) and
    its congruence in the relation at any proof that refl is reducible
    (idElimCongRedAny, from idElimCongRed). IdElimReflValid rewrites
    with the library's equations between substitutions (up_twice_subst,
    idElimMotive_Idsubst_eq).

    System: MLTTSigmaId. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Id.
From Loquat.MLTTSigmaId.Validity Require Import IrrelevancePER Escape.
From Loquat.LibLogRel Require Import ValidityDef ValidityInduction
  ValidityProperties.
From Loquat.MLTTSigmaId.Validity.Introductions Require Import Id.
From Loquat.MLTTSigmaId.Validity Require Import ValidityTactics.
From Loquat.LibLogRel Require Import ValidityIntroIdElim.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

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

  Lemma IdElimReflValid {Γ Γ' l A x P  P' hr y B z}
    (VΓ : [||-v Γ ≅ Γ' ])
    (VA : [_ ||-v<l> A ≅ B | VΓ])
    (Vxy : [_ ||-v<l> x ≅ y : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A B x y)
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (VIdxx := (IdValid VΓ VA Vxy Vxy))
    (Vrflx := reflValid VΓ VA Vxy _)
    (VPhr := substIdElimMotive VΓ VA Vxy VΓext VP Vxy VIdxx Vrflx)
    (Vhr : [_ ||-v<l> hr : _ | _ | VPhr ])
    (Vxz : [_ ||-v<l> x ≅ z : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId B y y | VΓ])
    (VRefl : [_ ||-v<l> tRefl B z : _ | _ | VId])
    (Vyy := urefl Vxy)
    (VPye := substIdElimMotive VΓ VA Vxy VΓext VP Vyy VId VRefl) :
    [_ ||-v<l> tIdElim A x P hr y (tRefl B z) ≅ hr : _ | _ | VPye].
  Proof.
    eapply redSubstValid.
    + constructor; intros; cbn; rewrite <-up_twice_subst.
      pose proof (Vuu0 := liftSubst' (idElimMotiveCtxIdValid VΓ VA Vxy) (liftSubst' VA Vσσ')).
      set (wfΔ' := wfc_cons _ _) in Vuu0.
      epose proof (Vuu := irrelevanceSubst _ VΓext _ wfΔ' Vuu0).
      instValid (lrefl Vσσ') ; instValid Vuu ; escape.
      eapply redtm_idElimRefl; tea.
      - now erewrite idElimMotive_Idsubst_eq.
      - now rewrite <-SigIdLaws.Refl_subst, up_twice_subst.
    + unfold idElimMotiveCtxEqStmt in *. (* TODO: there should be something cleaner here !!! *)
      unshelve (eapply irrValidTm; [|tea]); tea.
      1: now eapply lrefl.
      eapply substIdElimMotive.
      2: eapply lrefl, irrValidTy; tea; now eapply lrefl.
      1,2: irrValid.
      eapply reflValid; irrValid.
      Unshelve. 1,3,4: irrValid.
      unfold idElimMotiveCtxEqStmt; irrValid.
  Qed.

End IdElim.
