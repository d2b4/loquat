(** Decision of the typed algorithmic conversion of D5 between
    well-typed sides, by recursion on the left side's deep
    normalisation, a derivation in [Type] (Checker/DeepNormType.v).
    The pre-conditions are [inhabited] typings, enough to compute the
    weak-head normal form of the right side.

    Source: Adapted from MLTTSigmaId.Checker.ConvDecision, which follows
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), at commit 9ca549d: the conversion
    functions of theories/Checkers/Functions.v and their termination
    proof, the section ConversionTerminates of
    theories/Checkers/Termination.v, whose induction on deep
    normalisation this file uses to define the decision itself. The
    cases of universes, codes, decodings and lifts are written here.
    The file is over 250 lines and stays whole, as one induction.

    The file is D3's MLTTUniverses.Checker.ConvDecision, with the cases
    of unit, by η, booleans, sums and their codes.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances, MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.NormalisationType,
    MLTTTarget.TypingProperties.DeepNormDefinition,
    MLTTTarget.TypingProperties.DeepNormProperties,
    MLTTTarget.Algorithmic.ConvProperties,
    MLTTTarget.Checker.DecisionBasics, MLTTTarget.Checker.ConvInvariants,
    MLTTTarget.Checker.ConvInvariantsNeu,
    MLTTTarget.Checker.ConvInvariantsTerm,
    MLTTTarget.Checker.ConvInvariantsNeuBoolSum, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import PeanoNat.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  NormalisationType DeepNormDefinition DeepNormProperties.
From Loquat.MLTTTarget.Algorithmic Require Import ConvProperties.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  ConvInvariants ConvInvariantsNeu ConvInvariantsNeuBoolSum ConvInvariantsTerm.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** Call a recursive decision on pre-conditions given as a conjunction. *)
Ltac call IH args pre H :=
  let p := fresh "p" in pose proof pre as p;
  destruct (IH args (proj1 p) (proj2 p)) as [H|H]; clear p.

(** ** The decision, by recursion on deep normalisation *)

Section ConvDecision.

  Let PNormTy (Γ : context) (A : term) :=
    forall B, inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    dec ([Γ |-[al] A ≅ B]).
  Let PNfTy (Γ : context) (A : term) :=
    forall B, whnf B -> inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    dec ([Γ |-[al] A ≅h B]).
  Let PNeu (Γ : context) (A m : term) :=
    forall n, inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) -> dec ([Γ |-[al] m ~ n ▹ A]).
  Let PNeuRed (Γ : context) (A m : term) :=
    forall n, inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) -> dec ([Γ |-[al] m ~h n ▹ A]).
  Let PNormTm (Γ : context) (A t : term) :=
    forall u, inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    dec ([Γ |-[al] t ≅ u : A]).
  Let PNfTm (Γ : context) (A t : term) :=
    forall u, whnf u -> inhabited ([Γ |-[de] t : A]) ->
    inhabited ([Γ |-[de] u : A]) -> dec ([Γ |-[al] t ≅h u : A]).

  Definition _conv_dec :
    DeepNormInductionConcl PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
  Proof.
    subst PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
    apply DeepNormInduction ; cbn.
    (* reduction of terms *)
    - intros * HA Ht Hnf IH u ht hu.
      destruct (tm_norm_inh hu) as [u' Hu wu].
      call (IH u') wu (termConvRed_prem3 HA Ht Hu ht hu) Hc.
      + left ; now econstructor.
      + right ; intros Hc' ; inversion Hc' ; subst ; refold.
        pose proof (dnf_tm_whnf Hnf) as [].
        match goal with H : ConvTermRedAlg _ _ _ _ |- _ =>
          pose proof H as [? ?]%algo_conv_wh end.
        apply Hc.
        replace A' with A'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        replace t' with t'0 by (now eapply whred_det).
        replace u' with u'0 by (now eapply whred_det).
        assumption.
    (* zero *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* successor *)
    - intros * Ht IHt u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHt u (termSuccCongAlg_prem0 ht hu) Htu.
      + left ; now constructor.
      + no_conv ; now apply Htu.
    (* functions, by η-expansion *)
    - intros * wf Hf IHf g wg hf hg.
      call IHf (eta_expand g) (termFunConvAlg_prem2 hf hg) Hfg.
      + left ; now constructor.
      + no_conv ; now apply Hfg.
    (* pairs, by their projections *)
    - intros * wp Hfst IHfst Hsnd IHsnd q wq hp hq.
      call IHfst (tFst q) (termPairConvAlg_prem2 hp hq) Hf.
      2: no_conv ; now apply Hf.
      call IHsnd (tSnd q) (termPairConvAlg_prem3 Hf hp hq) Hs.
      + left ; now constructor.
      + no_conv ; now apply Hs.
    (* reflexivity *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* unit, by η *)
    - intros * wt u wu ht hu.
      left ; now apply termUnitConvAlg.
    (* true and false *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* injections, by their arguments *)
    - intros * Ha IHa u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHa u3 (termInlCongAlg_prem0 ht hu) Haa.
      + left ; now constructor.
      + no_conv ; now apply Haa.
    - intros * Hb IHb u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHb u3 (termInrCongAlg_prem0 ht hu) Hbb.
      + left ; now constructor.
      + no_conv ; now apply Hbb.
    (* the code of a universe *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      destruct (Nat.eq_dec j n0) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    (* the codes of the natural numbers and of the empty type *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    (* the codes of Π and Σ *)
    - intros * Ha IHa Hb IHb u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHa u1 (termcProdCongAlg_prem0 ht hu) Haa.
      2: no_conv ; now apply Haa.
      call IHb u2 (termcProdCongAlg_prem1 Haa ht hu) Hbb.
      + left ; now constructor.
      + no_conv ; now apply Hbb.
    - intros * Ha IHa Hb IHb u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHa u1 (termcSigCongAlg_prem0 ht hu) Haa.
      2: no_conv ; now apply Haa.
      call IHb u2 (termcSigCongAlg_prem1 Haa ht hu) Hbb.
      + left ; now constructor.
      + no_conv ; now apply Hbb.
    (* the code of identity types *)
    - intros * Ha IHa Hx IHx Hy IHy u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHa u1 (termcIdCongAlg_prem0 ht hu) Haa.
      2: no_conv ; now apply Haa.
      call IHx u2 (termcIdCongAlg_prem1 Haa ht hu) Hxx.
      2: no_conv ; now apply Hxx.
      call IHy u3 (termcIdCongAlg_prem2 Haa ht hu) Hyy.
      2: no_conv ; now apply Hyy.
      left ; now constructor.
    (* the codes of unit and booleans *)
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    - intros * wu ht hu.
      destruct u ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    (* the code of sums *)
    - intros * Ha IHa Hb IHb u wu ht hu.
      destruct u ; try solve [no_conv].
      call IHa u1 (termcSumCongAlg_prem0 ht hu) Haa.
      2: no_conv ; now apply Haa.
      call IHb u2 (termcSumCongAlg_prem1 ht hu) Hbb.
      + left ; now constructor.
      + no_conv ; now apply Hbb.
    (* neutrals at a positive type *)
    - intros * Hm IHm Hpos u wu ht hu.
      pose proof (dneu_whne Hm) as wm.
      call IHm u (termNeuConvAlg_prem0 ht hu) Hmu.
      + left ; now econstructor.
      + no_conv.
        all: try solve [inversion wm].
        apply Hmu.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
    (* variables *)
    - intros * Hin n0 hm hn.
      destruct n0 ; try solve [no_conv].
      destruct (Nat.eq_dec n n0) as [<-|Hn].
      + left ; now constructor.
      + no_conv ; now apply Hn.
    (* application *)
    - intros * Hn IHn Ht IHt n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0_1 (neuAppCongAlg_prem0 hm hn) Hnn.
      2:{ no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_red_conv_ty _ _ _ _ _ Hn H) end. }
      call IHt n0_2 (neuAppCongAlg_prem1 Hnn hm hn) Htu.
      + left ; now econstructor.
      + no_conv ; apply Htu.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          eapply algo_conv_det in Hnn ; [|exact H] end.
        now inversion Hnn ; subst.
    (* the recursor *)
    - intros * Hn IHn HP IHP Hz IHz Hs IHs n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0_4 (neuNatElimCong_prem0 hm hn) Hnn.
      2: no_conv ; now apply Hnn.
      call IHP n0_1 (neuNatElimCong_prem1 hm hn) HPP.
      2: no_conv ; now apply HPP.
      call IHz n0_2 (neuNatElimCong_prem2 HPP hm hn) Hzz.
      2: no_conv ; now apply Hzz.
      call IHs n0_3 (neuNatElimCong_prem3 HPP hm hn) Hss.
      2: no_conv ; now apply Hss.
      left ; now econstructor.
    (* the eliminator of the empty type *)
    - intros * He IHe HP IHP n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHe n0_2 (neuEmptyElimCong_prem0 hm hn) Hee.
      2: no_conv ; now apply Hee.
      call IHP n0_1 (neuEmptyElimCong_prem1 hm hn) HPP.
      2: no_conv ; now apply HPP.
      left ; now econstructor.
    (* first projection *)
    - intros * Hn IHn n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0 (neuFstCongAlg_prem0 hm hn) Hnn.
      + left ; now econstructor.
      + no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          pose proof (dneu_red_conv_ty _ _ _ _ _ Hn H) as Heq end.
        now inversion Heq ; subst.
    (* second projection *)
    - intros * Hn IHn n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0 (neuSndCongAlg_prem0 hm hn) Hnn.
      + left ; now econstructor.
      + no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          pose proof (dneu_red_conv_ty _ _ _ _ _ Hn H) as Heq end.
        now inversion Heq ; subst.
    (* the eliminator of identity types *)
    - intros * Hn IHn HP IHP Hhr IHhr n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0_6 (neuIdElimCong_prem0 hm hn) Hnn.
      2:{ no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_red_conv_ty _ _ _ _ _ Hn H) end. }
      call IHP n0_3 (neuIdElimCong_prem1 Hnn hm hn) HPP.
      2: no_conv ; now apply HPP.
      call IHhr n0_4 (neuIdElimCong_prem2 Hnn HPP hm hn) Hhh.
      2: no_conv ; now apply Hhh.
      left ; now econstructor.
    (* the eliminator of booleans *)
    - intros * Hn IHn HP IHP Ht IHt Hf IHf n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0_4 (neuBoolElimCong_prem0 hm hn) Hnn.
      2: no_conv ; now apply Hnn.
      call IHP n0_1 (neuBoolElimCong_prem1 hm hn) HPP.
      2: no_conv ; now apply HPP.
      call IHt n0_2 (neuBoolElimCong_prem2 HPP hm hn) Htt.
      2: no_conv ; now apply Htt.
      call IHf n0_3 (neuBoolElimCong_prem3 HPP hm hn) Hff.
      2: no_conv ; now apply Hff.
      left ; now econstructor.
    (* the eliminator of sums *)
    - intros * Hn IHn HP IHP Hl IHl Hr IHr n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0_6 (neuSumElimCong_prem0 hm hn) Hnn.
      2:{ no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_red_conv_ty _ _ _ _ _ Hn H) end. }
      call IHP n0_3 (neuSumElimCong_prem1 Hnn hm hn) HPP.
      2: no_conv ; now apply HPP.
      call IHl n0_4 (neuSumElimCong_prem2 Hnn HPP hm hn) Hll.
      2: no_conv ; now apply Hll.
      call IHr n0_5 (neuSumElimCong_prem3 Hnn HPP hm hn) Hrr.
      2: no_conv ; now apply Hrr.
      left ; now econstructor.
    (* lifts *)
    - intros * Hn IHn n0 hm hn.
      destruct n0 ; try solve [no_conv].
      call IHn n0 (neuLiftCongAlg_prem0 hm hn) Hnn.
      + left ; now econstructor.
      + no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          pose proof (dneu_red_conv_ty _ _ _ _ _ Hn H) as Heq end.
        now inversion Heq ; subst.
    (* reduction of the type of a neutral *)
    - intros * Hm IHm HA wA' n hm hn.
      destruct (IHm n hm hn) as [Hmn|Hmn].
      + left ; now econstructor.
      + no_conv ; apply Hmn.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
    (* reduction of types *)
    - intros * HA Hnf IH B hA hB.
      destruct (ty_norm_inh hB) as [B' HB wB].
      call (IH B') wB (typeConvRed_prem2 HA HB hA hB) Hc.
      + left ; now econstructor.
      + right ; intros Hc' ; inversion Hc' ; subst ; refold.
        pose proof (dnf_ty_isType Hnf).
        match goal with H : ConvTypeRedAlg _ _ _ |- _ =>
          pose proof H as [? ?]%algo_conv_wh end.
        apply Hc.
        replace A' with A'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        replace B' with B'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        assumption.
    (* universes *)
    - intros * wB hA hB.
      destruct B ; try solve [no_conv].
      destruct (Nat.eq_dec l n) as [<-|e] ; [|no_conv ; congruence].
      left ; now constructor.
    (* Π *)
    - intros * HA IHA HB IHB B0 wB hA hB.
      destruct B0 ; try solve [no_conv].
      call IHA B0_1 (typePiCongAlg_prem0 hA hB) HAA.
      2: no_conv ; now apply HAA.
      call IHB B0_2 (typePiCongAlg_prem1 HAA hA hB) HBB.
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* natural numbers *)
    - intros * wB hA hB.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    (* the empty type *)
    - intros * wB hA hB.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    (* Σ *)
    - intros * HA IHA HB IHB B0 wB hA hB.
      destruct B0 ; try solve [no_conv].
      call IHA B0_1 (typeSigCongAlg_prem0 hA hB) HAA.
      2: no_conv ; now apply HAA.
      call IHB B0_2 (typeSigCongAlg_prem1 HAA hA hB) HBB.
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* identity types *)
    - intros * HA IHA Hx IHx Hy IHy B0 wB hA hB.
      destruct B0 ; try solve [no_conv].
      call IHA B0_1 (typeIdCongAlg_prem0 hA hB) HAA.
      2: no_conv ; now apply HAA.
      call IHx B0_2 (typeIdCongAlg_prem1 HAA hA hB) Hxx.
      2: no_conv ; now apply Hxx.
      call IHy B0_3 (typeIdCongAlg_prem2 HAA hA hB) Hyy.
      2: no_conv ; now apply Hyy.
      left ; now constructor.
    (* unit and booleans *)
    - intros * wB hA hB.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    - intros * wB hA hB.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    (* sums *)
    - intros * HA IHA HB IHB B0 wB hA hB.
      destruct B0 ; try solve [no_conv].
      call IHA B0_1 (typeSumCongAlg_prem0 hA hB) HAA.
      2: no_conv ; now apply HAA.
      call IHB B0_2 (typeSumCongAlg_prem1 hA hB) HBB.
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* decodings of neutral codes *)
    - intros * wm Hm IHm B wB hA hB.
      destruct B ; try solve [no_conv].
      destruct (whne_dec (tEl B)) as [wB'|wB'] ; [|no_conv ; contradiction].
      call IHm B (typeElNeuConvAlg_prem2 hA hB) HmB.
      + left ; now econstructor.
      + no_conv ; apply HmB.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
  Defined. (* computes: a decider, run by reduction *)

End ConvDecision.
