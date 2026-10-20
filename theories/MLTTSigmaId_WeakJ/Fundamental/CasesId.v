(** The cases of the fundamental lemma for D2-W for identity types: the
    type former, reflexivity, the eliminator J, their congruences and
    the term tIdElimComp (FundTmIdElimComp, FundTmEqIdElimComp).

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d, its section Fundamental
    from FundTyId to FundTmEqIdElimCong; the cases of tIdElimComp,
    which replace upstream's FundTmEqIdElimRefl, are written here.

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
    LibLogRel.HoistLetIn,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe, .Id, .IdElim,
    MLTTSigmaId_WeakJ.Fundamental.Definitions.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Irrelevance IrrelevancePER Properties
  ValidityTactics.
From Loquat.LibLogRel Require HoistLetIn.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe Id IdElim.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Definitions.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

Section FundamentalCasesId.
  Context `{GenericTypingProperties}.

  Lemma FundTyId : forall (Γ : context) (A x y : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTy Γ (tId A x y).
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    unshelve eapply IdValid; try irrValid.
  Qed.


  Lemma FundTmId : forall (Γ : context) (A x y : term),
    FundTm Γ U A -> FundTm Γ A x -> FundTm Γ A y -> FundTm Γ U (tId A x y).
  Proof.
      intros * [] [] [].
      unshelve econstructor; tea.
      1: eapply UValid.
      unshelve eapply IdValidU ; cycle 1; first [exact one| irrValid].
  Qed.

  Lemma FundTmRefl : forall (Γ : context) (A x : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ (tId A x x) (tRefl A x).
  Proof.
    intros * [] []; unshelve econstructor.
    3: now eapply reflValid.
    now eapply IdValid.
  Qed.

  Lemma FundTmIdElim : forall (Γ : context) (A x P hr y e : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ A y -> FundTm Γ (tId A x y) e -> FundTm Γ P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros * [] [?? Vx] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr) _ _ _ _ VP _ _ _ Ve).
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    now unshelve econstructor.
  Qed.

  Lemma FundTyEqId : forall (Γ : context) (A A' x x' y y' : term),
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTyEq Γ (tId A x y) (tId A' x' y').
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdCong : forall (Γ : context) (A A' x x' y y' : term),
    FundTmEq Γ U A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTmEq Γ U (tId A x y) (tId A' x' y').
  Proof.
    intros * [] [] []; unshelve econstructor.
    3: unshelve (eapply IdValidU; first [irrValid | tea]).
    all: first [exact one | eassumption | irrValid].
  Qed.

  Lemma FundTmEqReflCong : forall (Γ : context) (A A' x x' : term),
    FundTyEq Γ A A' -> FundTmEq Γ A x x' -> FundTmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
  Proof.
    intros * [] []; unshelve econstructor; tea.
    2: eapply reflValid; try irrValid.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdElimCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' ->
    FundTyEq ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
    FundTmEq Γ P[tRefl A x .: x..] hr hr' ->
    FundTmEq Γ A y y' ->
    FundTmEq Γ (tId A x y) e e' -> FundTmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
  Proof.
    intros * [] [?? Vx] [? VA'] [?? Vx'] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (VΓext :=idElimMotiveCtxEq (x:=x) (x':=x') _ VA' _); [irrValid|].
    unfold idElimMotiveCtxEqStmt in *.
    assert (VPext : [ _ ||-v<one> P ≅ P' | VΓext]) by irrValid.
    unshelve epose proof (VId := IdValid (x:=x) (x':=x') (y:=y) (y':=y') _ VA' _ _).
    1-2: irrValid.
    assert (Ve' : [_ ||-v<one> e ≅ e' : _ | _ | VId]) by irrValid.
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr') _ _ _ _ VPext _ _ VId Ve').
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    unshelve econstructor; tea.
    1: irrValid.
    eapply irrValidTm; tea.
    irrValid.
    Unshelve. tea.
  Qed.


  Lemma FundTmIdElimComp : forall (Γ : context) (A x P hr : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)
      (tIdElimComp A x P hr).
  Proof.
    intros * FA Fx FP Fhr.
    pose proof (FJ := FundTmIdElim _ _ _ _ _ _ _ FA Fx FP Fhr Fx (FundTmRefl _ _ _ FA Fx)).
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
    pose proof (FJ := FundTmEqIdElimCong _ _ _ _ _ _ _ _ _ _ _ _ _ FA Fx FAA' Fxx' FPP'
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
