(** D5's fundamental lemma: every declarative judgment is valid, a
    context outright and a type, term or conversion at some level, for
    any instance of the generic typing interface.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (Fundamental), by one
    mutual induction on derivations whose cases are those of
    MLTTTarget.Fundamental.CasesUnitBool and .CasesSum and of
    LibLogRel.FundamentalCasesTypingProp, .FundamentalCasesTypingSigIdProp,
    .FundamentalCasesTypingCodesProp, .FundamentalCasesConvProp,
    .FundamentalCasesConvElProp, .FundamentalCasesConvSigIdProp and
    .FundamentalCasesConvCodesProp at D5's validity.

    The file is D3's MLTTUniverses.Fundamental.Fundamental, with the
    cases of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.Validity Require Import Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Var Pi Lambda Eta Nat Empty Sigma SigmaPair SigmaEta Id IdElim Decoding LiftCodes.
From Loquat.LibLogRel Require Import FundamentalCasesTypingProp
  FundamentalCasesTypingSigIdProp FundamentalCasesTypingCodesProp
  FundamentalCasesConvProp
  FundamentalCasesConvElProp FundamentalCasesConvSigIdProp
  FundamentalCasesConvCodesProp.
From Loquat.MLTTTarget.Fundamental Require Import Definitions
  CasesUnitBool CasesSum.

Section Fundamental.
  Context `{GenericTypingProperties}.
  Import DeclarativeTypingData.

  (** The cumulativity of validity, as LibLogRel's
      FundamentalCasesConvSigIdProp takes it, and the lowering of the
      terms of a decoding to the level of its code. *)
  Local Notation h_tycumu := (fun _ _ _ _ _ => VTyEq_cumu).
  Local Notation h_tmcumu := (fun _ _ _ _ _ _ => VTmEq_cumu).
  Local Notation h_ellevel := (fun _ _ _ _ _ _ _ _ => VTmEq_El_level).

  (** The equivalence rules and the rules of the type formers, of
      decoding, of functions, ℕ and the empty type, as LibLogRel's
      FundamentalCasesConvProp and FundamentalCasesConvElProp take
      them. *)
  Local Notation h_tysym := (fun _ _ _ _ => VTyEq_sym).
  Local Notation h_tytrans := (fun _ _ _ _ _ _ => VTyEq_trans).
  Local Notation h_tmsym := (fun _ _ _ _ _ => VTmEq_sym).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ => VTmEq_trans).
  Local Notation h_tmconv := (fun _ _ _ _ _ _ _ => VTmEq_conv).
  Local Notation h_eta := (fun f => eta_expand f).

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
    - exact (FundConNil_prop _ _).
    - eapply (FundConCons_prop _ _ (fun _ _ _ => VCtx_snoc)); eassumption.
    (* types *)
    - eapply (FundTyU_prop _ _ (fun _ _ _ => VTyEq_U)); eassumption.
    - eapply (FundTyPi_prop _ _ h_tycumu (fun _ _ _ _ _ _ => VTyEq_prod)); eassumption.
    - eapply (FundTyNat_prop _ _ (fun _ _ => VTyEq_nat)); eassumption.
    - eapply (FundTyEmpty_prop _ _ (fun _ _ => VTyEq_empty)); eassumption.
    - eapply (FundTySig_prop _ _ h_tycumu (fun _ _ _ _ _ _ => VTyEq_sig)); eassumption.
    - eapply (FundTyId_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ => VTyEq_Id)); eassumption.
    - eapply FundTyUnit; eassumption.
    - eapply FundTyBool; eassumption.
    - eapply FundTySum; eassumption.
    - eapply (FundTyEl_prop _ _ (fun _ _ _ _ _ => VTyEq_El)); eassumption.
    (* terms *)
    - eapply (FundTmVar_prop _ _ (fun _ _ _ => VTmEq_var)); eassumption.
    - eapply (FundTmLambda_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ => VTmEq_lam)); eassumption.
    - eapply (FundTmApp_prop _ _ h_tmcumu (fun _ _ _ _ _ _ _ _ => VTmEq_app)); eassumption.
    - eapply (FundTmZero_prop _ _ (fun _ _ => VTmEq_zero)); eassumption.
    - eapply (FundTmSucc_prop _ _ (fun _ _ _ _ => VTmEq_succ)); eassumption.
    - eapply (FundTmNatElim_prop _ _ elimSuccHypTy h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ => VTmEq_natElim)); eassumption.
    - eapply (FundTmEmptyElim_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_emptyElim)); eassumption.
    - eapply (FundTmPair_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => VTmEq_pair)); eassumption.
    - eapply (FundTmFst_prop (Sig := tSig) _ _ (fun _ _ _ _ _ _ => VTmEq_fst)); eassumption.
    - eapply (FundTmSnd_prop (Sig := tSig) _ _ (fun _ _ _ _ _ _ => VTmEq_snd)); eassumption.
    - eapply (FundTmRefl_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_refl)); eassumption.
    - eapply (FundTmIdElim_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => VTmEq_IdElim)); eassumption.
    - eapply FundTmTt; eassumption.
    - eapply FundTmTrue; eassumption.
    - eapply FundTmFalse; eassumption.
    - eapply FundTmBoolElim; eassumption.
    - eapply FundTmInl; eassumption.
    - eapply FundTmInr; eassumption.
    - eapply FundTmSumElim; eassumption.
    - eapply (FundTmcU_prop _ _ cU (fun _ _ _ _ => VTmEq_cU)); eassumption.
    - eapply (FundTmcNat_prop _ _ cNat (fun _ _ _ => VTmEq_cNat)); eassumption.
    - eapply (FundTmcEmpty_prop _ _ cEmpty (fun _ _ _ => VTmEq_cEmpty)); eassumption.
    - eapply (FundTmcProd_prop _ _ cProd h_tmcumu (fun _ _ _ _ _ _ _ => VTmEq_cProd)); eassumption.
    - eapply (FundTmcSig_prop _ _ cSig h_tmcumu (fun _ _ _ _ _ _ _ => VTmEq_cSig)); eassumption.
    - eapply (FundTmcId_prop _ _ cId h_tmcumu h_ellevel
        (fun _ _ _ _ _ _ _ _ _ => VTmEq_cId)); eassumption.
    - eapply FundTmcUnit; eassumption.
    - eapply FundTmcBool; eassumption.
    - eapply FundTmcSum; eassumption.
    - eapply (FundTmcLift_prop _ _ (fun _ _ _ _ _ _ => VTmEq_cLift)); eassumption.
    - eapply (FundTmConv_prop _ _ h_tysym h_tmconv); eassumption.
    (* conversion of types *)
    - eapply (FundTyEqPiCong_prop _ _ h_tycumu (fun _ _ _ _ _ _ => VTyEq_prod)); eassumption.
    - eapply (FundTyEqSigCong_prop _ _ h_tycumu (fun _ _ _ _ _ _ => VTyEq_sig)); eassumption.
    - eapply (FundTyEqIdCong_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ => VTyEq_Id)); eassumption.
    - eapply FundTyEqSumCong; eassumption.
    - eapply (FundTyEqRefl_prop _ _); eassumption.
    - eapply (FundTyEqElCong_prop _ _ (fun _ _ _ _ _ => VTyEq_El)); eassumption.
    - eapply (FundTyEqElU_prop _ _ cU (fun _ _ _ => VTyEq_El_cU)); eassumption.
    - eapply (FundTyEqElNat_prop _ _ cNat (fun _ _ _ => VTyEq_El_cNat)); eassumption.
    - eapply (FundTyEqElEmpty_prop _ _ cEmpty (fun _ _ _ => VTyEq_El_cEmpty)); eassumption.
    - eapply (FundTyEqElProd_prop _ _ cProd h_tmcumu
        (fun _ _ _ _ _ => VTyEq_El_cProd)); eassumption.
    - eapply (FundTyEqElSig_prop _ _ cSig h_tmcumu
        (fun _ _ _ _ _ => VTyEq_El_cSig)); eassumption.
    - eapply (FundTyEqElId_prop _ _ cId h_ellevel
        (fun _ _ _ _ _ _ => VTyEq_El_cId)); eassumption.
    - eapply FundTyEqElUnit; eassumption.
    - eapply FundTyEqElBool; eassumption.
    - eapply FundTyEqElSum; eassumption.
    - eapply (FundTyEqElLift_prop _ _ (fun _ _ _ _ _ => VTyEq_El_lift)); eassumption.
    - eapply (FundTyEqSym_prop _ _ h_tysym); eassumption.
    - eapply (FundTyEqTrans_prop _ _ h_tytrans); eassumption.
    (* conversion of terms *)
    - eapply (FundTmEqBRed_prop _ _ h_tmcumu (fun _ _ _ _ _ _ => VTmEq_beta)); eassumption.
    - eapply (FundTmEqAppCong_prop _ _ h_tmcumu
        (fun _ _ _ _ _ _ _ _ => VTmEq_app)); eassumption.
    - eapply (FundTmEqLambdaCong_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ => VTmEq_lam)); eassumption.
    - eapply (FundTmEqFunEta_prop (Prod := tProd) (Lam := tLambda) _ _ h_eta
        (fun _ _ _ _ _ => VTmEq_eta)); eassumption.
    - eapply (FundTmEqSuccCong_prop _ _ (fun _ _ _ _ => VTmEq_succ)); eassumption.
    - eapply (FundTmEqNatElimCong_prop _ _ elimSuccHypTy h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ _ _ _ _ => VTmEq_natElim)); eassumption.
    - eapply (FundTmEqNatElimZero_prop _ _ elimSuccHypTy h_tycumu h_tmcumu
        (fun _ _ _ _ _ => VTmEq_natElim_zero)); eassumption.
    - eapply (FundTmEqNatElimSucc_prop _ _ elimSuccHypTy h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_natElim_succ)); eassumption.
    - eapply (FundTmEqEmptyElimCong_prop _ _ h_tycumu h_tmcumu
        (fun _ _ _ _ _ _ => VTmEq_emptyElim)); eassumption.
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
    - eapply FundTmEqUnitEta; eassumption.
    - eapply FundTmEqBoolElimCong; eassumption.
    - eapply FundTmEqBoolElimTrue; eassumption.
    - eapply FundTmEqBoolElimFalse; eassumption.
    - eapply FundTmEqInlCong; eassumption.
    - eapply FundTmEqInrCong; eassumption.
    - eapply FundTmEqSumElimCong; eassumption.
    - eapply FundTmEqSumElimInl; eassumption.
    - eapply FundTmEqSumElimInr; eassumption.
    - eapply (FundTmEqcProdCong_prop _ _ cProd h_tmcumu
        (fun _ _ _ _ _ _ _ => VTmEq_cProd)); eassumption.
    - eapply (FundTmEqcSigCong_prop _ _ cSig h_tmcumu
        (fun _ _ _ _ _ _ _ => VTmEq_cSig)); eassumption.
    - eapply (FundTmEqcIdCong_prop _ _ cId h_tmcumu h_ellevel
        (fun _ _ _ _ _ _ _ _ _ => VTmEq_cId)); eassumption.
    - eapply FundTmEqcSumCong; eassumption.
    - eapply (FundTmEqcLiftCong_prop _ _
        (fun _ _ _ _ _ _ => VTmEq_cLift)); eassumption.
    - eapply (FundTmEqcLiftU_prop _ _ cU
        (fun _ _ _ _ => VTmEq_cLift_cU)); eassumption.
    - eapply (FundTmEqcLiftNat_prop _ _ cNat
        (fun _ _ _ => VTmEq_cLift_cNat)); eassumption.
    - eapply (FundTmEqcLiftEmpty_prop _ _ cEmpty
        (fun _ _ _ => VTmEq_cLift_cEmpty)); eassumption.
    - eapply (FundTmEqcLiftProd_prop _ _ cProd h_tmcumu
        (fun _ _ _ _ _ => VTmEq_cLift_cProd)); eassumption.
    - eapply (FundTmEqcLiftSig_prop _ _ cSig h_tmcumu
        (fun _ _ _ _ _ => VTmEq_cLift_cSig)); eassumption.
    - eapply (FundTmEqcLiftId_prop _ _ cId h_tmcumu h_ellevel
        (fun _ _ _ _ _ _ => VTmEq_cLift_cId)); eassumption.
    - eapply FundTmEqcLiftUnit; eassumption.
    - eapply FundTmEqcLiftBool; eassumption.
    - eapply FundTmEqcLiftSum; eassumption.
    - eapply (FundTmEqRefl_prop _ _); eassumption.
    - eapply (FundTmEqConv_prop _ _ h_tysym h_tmconv); eassumption.
    - eapply (FundTmEqSym_prop _ _ h_tmsym); eassumption.
    - eapply (FundTmEqTrans_prop _ _ h_tmcumu h_tmtrans); eassumption.
  Qed.
End Fundamental.
