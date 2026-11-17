(** The cases of the fundamental lemma for D2-W at the term tIdElimComp
    (FundTmIdElimComp, FundTmEqIdElimComp). The other cases at identity
    types, which D2 shares, are LibLogRel's FundamentalCasesId.v and,
    for J and its congruence, FundamentalCasesIdElim.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d, its section Fundamental:
    the cases of tIdElimComp replace upstream's FundTmEqIdElimRefl.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import IrrelevancePER
  ValidityTactics.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Id IdElim.
From Loquat.LibLogRel Require Import FundamentalDef FundamentalCasesId
  FundamentalCasesIdElim.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

Section FundamentalCasesId.
  Context `{GenericTypingProperties}.


  Lemma FundTmIdElimComp : forall (Γ : context) (A x P hr : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)
      (tIdElimComp A x P hr).
  Proof.
    intros * FA Fx FP Fhr.
    pose proof (FJ := FundTmIdElim IdElim_subst idElimCongRedAny
      _ _ _ _ _ _ _ FA Fx FP Fhr Fx (FundTmRefl _ _ _ FA Fx)).
    assert (FPhr : FundTy Γ P[tRefl A x .: x..]) by (destruct Fhr; now econstructor).
    destruct (FundTyId _ _ _ _ FPhr FJ Fhr) as [? VIc].
    destruct FA, Fx as [?? Vx], FP as [? VP], Fhr as [?? Vhr].
    econstructor.
    unshelve eapply (IdElimCompValid _ _ _ _ _ _ VIc).
    1,2: irrValid.
    1: exact VΓ2.
    1: exact VP.
    irrValid.
  Qed.

  Lemma FundTmEqIdElimComp : forall (Γ : context) (A A' x x' P P' hr hr' : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' ->
    FundTyEq ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
    FundTmEq Γ P[tRefl A x .: x..] hr hr' ->
    FundTmEq Γ (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)
      (tIdElimComp A x P hr) (tIdElimComp A' x' P' hr').
  Proof.
    intros * FA Fx FAA' Fxx' FPP' Fhrhr'.
    pose proof (FJ := FundTmEqIdElimCong IdElim_subst
      idElimCongRedAny _ _ _ _ _ _ _ _ _ _ _ _ _ FA Fx FAA' Fxx' FPP'
      Fhrhr' Fxx' (FundTmEqReflCong _ _ _ _ _ FAA' Fxx')).
    destruct FA, Fx as [?? Vx], FAA' as [? VA'], Fxx' as [?? Vx'], FPP' as [? VP],
      Fhrhr' as [?? Vhr], FJ as [?? VJ].
    unshelve epose proof (VΓext := idElimMotiveCtxEq (x:=x) (x':=x') _ VA' _); [irrValid|].
    unfold idElimMotiveCtxEqStmt in *.
    assert (VPext : [ _ ||-v<one> P ≅ P' | VΓext]) by irrValid.
    unshelve epose proof (VIdxx := IdValid (x:=x) (x':=x') (y:=x) (y':=x') _ VA' _ _).
    1-2: irrValid.
    unshelve epose proof (VPhr := substIdElimMotive _ VA' _ VΓext VPext _ VIdxx
      (reflValid (x':=x') _ VA' _ VIdxx)).
    1-3: irrValid.
    unshelve epose proof (VIc := IdValid
      (x := tIdElim A x P hr x (tRefl A x)) (x' := tIdElim A' x' P' hr' x' (tRefl A' x'))
      (y := hr) (y' := hr') _ VPhr _ _).
    1,2: irrValid.
    unshelve epose proof (Vc := IdElimCompValid _ VA' _ VΓext VPext _ VIc).
    1,2: irrValid.
    unshelve econstructor; tea.
    1: irrValid.
    irrValid.
  Qed.
End FundamentalCasesId.
