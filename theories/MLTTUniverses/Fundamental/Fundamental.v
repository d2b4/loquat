(** D3's fundamental lemma: every declarative judgment is valid, a
    context outright and a type, term or conversion at some level, for
    any instance of the generic typing interface.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (Fundamental), by one
    mutual induction on derivations whose cases are those of
    MLTTUniverses.Fundamental.CasesTyping, .CasesConv and
    .CasesConvCodes and of LibLogRel.FundamentalCasesConvSigIdProp at
    D3's validity.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTUniverses.Validity Require Import Structural.
From Loquat.MLTTUniverses.Validity.Introductions Require Import Sigma
  SigmaPair SigmaEta Id IdElim.
From Loquat.LibLogRel Require Import FundamentalCasesConvSigIdProp.
From Loquat.MLTTUniverses.Fundamental Require Import Definitions
  CasesTyping CasesConv CasesConvCodes.

Section Fundamental.
  Context `{GenericTypingProperties}.
  Import DeclarativeTypingData.

  (** The cumulativity of validity, as LibLogRel's
      FundamentalCasesConvSigIdProp takes it. *)
  Local Notation h_tycumu := (fun _ _ _ _ _ => VTyEq_cumu).
  Local Notation h_tmcumu := (fun _ _ _ _ _ _ => VTmEq_cumu).

  Theorem Fundamental :
    (forall Γ : context, [ |-[ de ] Γ ] -> FundCon (ta := ta) Γ)
    × (forall (Γ : context) (A : term), [Γ |-[ de ] A] -> FundTy (ta := ta) Γ A)
    × (forall (Γ : context) (A t : term), [Γ |-[ de ] t : A] ->
        FundTm (ta := ta) Γ A t)
    × (forall (Γ : context) (A B : term), [Γ |-[ de ] A ≅ B] ->
        FundTyEq (ta := ta) Γ A B)
    × (forall (Γ : context) (A t u : term), [Γ |-[ de ] t ≅ u : A] ->
        FundTmEq (ta := ta) Γ A t u).
  Proof.
    apply WfDeclInduction; intros.
    (* contexts *)
    - exact FundConNil.
    - eapply FundConCons; eassumption.
    (* types *)
    - eapply FundTyU; eassumption.
    - eapply FundTyPi; eassumption.
    - eapply FundTyNat; eassumption.
    - eapply FundTyEmpty; eassumption.
    - eapply FundTySig; eassumption.
    - eapply FundTyId; eassumption.
    - eapply FundTyEl; eassumption.
    (* terms *)
    - eapply FundTmVar; eassumption.
    - eapply FundTmLambda; eassumption.
    - eapply FundTmApp; eassumption.
    - eapply FundTmZero; eassumption.
    - eapply FundTmSucc; eassumption.
    - eapply FundTmNatElim; eassumption.
    - eapply FundTmEmptyElim; eassumption.
    - eapply FundTmPair; eassumption.
    - eapply FundTmFst; eassumption.
    - eapply FundTmSnd; eassumption.
    - eapply FundTmRefl; eassumption.
    - eapply FundTmIdElim; eassumption.
    - eapply FundTmcU; eassumption.
    - eapply FundTmcNat; eassumption.
    - eapply FundTmcEmpty; eassumption.
    - eapply FundTmcProd; eassumption.
    - eapply FundTmcSig; eassumption.
    - eapply FundTmcId; eassumption.
    - eapply FundTmcLift; eassumption.
    - eapply FundTmConv; eassumption.
    (* conversion of types *)
    - eapply FundTyEqPiCong; eassumption.
    - eapply FundTyEqSigCong; eassumption.
    - eapply FundTyEqIdCong; eassumption.
    - eapply FundTyEqRefl; eassumption.
    - eapply FundTyEqElCong; eassumption.
    - eapply FundTyEqElU; eassumption.
    - eapply FundTyEqElNat; eassumption.
    - eapply FundTyEqElEmpty; eassumption.
    - eapply FundTyEqElProd; eassumption.
    - eapply FundTyEqElSig; eassumption.
    - eapply FundTyEqElId; eassumption.
    - eapply FundTyEqElLift; eassumption.
    - eapply FundTyEqSym; eassumption.
    - eapply FundTyEqTrans; eassumption.
    (* conversion of terms *)
    - eapply FundTmEqBRed; eassumption.
    - eapply FundTmEqAppCong; eassumption.
    - eapply FundTmEqLambdaCong; eassumption.
    - eapply FundTmEqFunEta; eassumption.
    - eapply FundTmEqSuccCong; eassumption.
    - eapply FundTmEqNatElimCong; eassumption.
    - eapply FundTmEqNatElimZero; eassumption.
    - eapply FundTmEqNatElimSucc; eassumption.
    - eapply FundTmEqEmptyElimCong; eassumption.
    - eapply (FundTmEqPairCong_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => VTmEq_pair)); eassumption.
    - eapply (FundTmEqPairEta_prop
        _ _ (fun _ _ _ _ _ => VTmEq_pair_eta)); eassumption.
    - eapply (FundTmEqFstCong_prop (Sig := tSig) _ _
        (fun _ _ _ _ _ _ => VTmEq_fst)); eassumption.
    - eapply (FundTmEqFstBeta_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_fst_beta)); eassumption.
    - eapply (FundTmEqSndCong_prop (Sig := tSig) _ _
        (fun _ _ _ _ _ _ => VTmEq_snd)); eassumption.
    - eapply (FundTmEqSndBeta_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_snd_beta)); eassumption.
    - eapply (FundTmEqReflCong_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_refl)); eassumption.
    - eapply (FundTmEqIdElim_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => VTmEq_IdElim)); eassumption.
    - eapply (FundTmEqIdElimRefl_prop
        _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ => VTmEq_IdElim_refl)); eassumption.
    - eapply FundTmEqcProdCong; eassumption.
    - eapply FundTmEqcSigCong; eassumption.
    - eapply FundTmEqcIdCong; eassumption.
    - eapply FundTmEqcLiftCong; eassumption.
    - eapply FundTmEqcLiftU; eassumption.
    - eapply FundTmEqcLiftNat; eassumption.
    - eapply FundTmEqcLiftEmpty; eassumption.
    - eapply FundTmEqcLiftProd; eassumption.
    - eapply FundTmEqcLiftSig; eassumption.
    - eapply FundTmEqcLiftId; eassumption.
    - eapply FundTmEqRefl; eassumption.
    - eapply FundTmEqConv; eassumption.
    - eapply FundTmEqSym; eassumption.
    - eapply FundTmEqTrans; eassumption.
  Qed.
End Fundamental.
