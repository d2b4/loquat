(** Decision of the typed algorithmic conversion of D2-W
    between well-typed sides, by recursion on deep normalisation.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), at commit 9ca549d: the conversion functions of
    theories/Checkers/Functions.v and their termination proof, the
    section ConversionTerminates of theories/Checkers/Termination.v,
    whose induction on deep normalisation this file uses to define the
    decision itself, without the partial-function monad. The case of
    J, whose arguments are all compared by conversion, and that of
    tIdElimComp are written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Normalisation,
    MLTTSigmaId_WeakJ.TypingProperties.NormalisationDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeepNormDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeepNormProperties,
    MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.ConvProperties,
    MLTTSigmaId_WeakJ.Algorithmic.ConvInvariants,
    MLTTSigmaId_WeakJ.Algorithmic.ConvInvariantsElim,
    MLTTSigmaId_WeakJ.Algorithmic.ConvInvariantsTerm,
    MLTTSigmaId_WeakJ.Algorithmic.ConvInvariantsSigId,
    MLTTSigmaId_WeakJ.Checker.DecisionBasics, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import PeanoNat.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Normalisation NormalisationDefinition DeepNormDefinition
  DeepNormProperties.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import ConvSoundness
  ConvProperties ConvInvariants ConvInvariantsElim ConvInvariantsTerm
  ConvInvariantsSigId.
From Loquat.MLTTSigmaId_WeakJ.Checker Require Import DecisionBasics.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

(** ** The decision, by recursion on deep normalisation *)

Section ConvDecision.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Let PNormTy (Γ : context) (A : term) :=
    forall B, [Γ |-[de] A] × [Γ |-[de] B] -> dec ([Γ |-[al] A ≅ B]).
  Let PNfTy (Γ : context) (A : term) :=
    forall B, whnf B -> [Γ |-[de] A] × [Γ |-[de] B] -> dec ([Γ |-[al] A ≅h B]).
  Let PNeu (Γ : context) (A m : term) :=
    forall n, well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    dec ([Γ |-[al] m ~ n ▹ A]).
  Let PNeuRed (Γ : context) (A m : term) :=
    forall n, well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    dec ([Γ |-[al] m ~h n ▹ A]).
  Let PNormTm (Γ : context) (A t : term) :=
    forall u, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> dec ([Γ |-[al] t ≅ u : A]).
  Let PNfTm (Γ : context) (A t : term) :=
    forall u, whnf u -> [Γ |-[de] t : A] × [Γ |-[de] u : A] ->
    dec ([Γ |-[al] t ≅h u : A]).

  Definition _conv_dec :
    DeepNormInductionConcl PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
  Proof.
    subst PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
    apply DeepNormInduction ; cbn.
    (* reduction of terms *)
    - intros * HA Ht Hnf IH u Hpre.
      destruct (tm_norm (snd Hpre)) as [u' Hu wu].
      destruct (IH u' wu) as [Hc|Hc].
      1: now eapply termConvRed_prem3.
      + left ; now econstructor.
      + right ; intros Hc' ; inversion Hc' ; subst ; refold.
        eapply dnf_whnf in Hnf as [].
        match goal with H : ConvTermRedAlg _ _ _ _ |- _ =>
          pose proof H as [? ? ?]%algo_conv_wh end.
        apply Hc.
        replace A' with A'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        replace t' with t'0 by (now eapply whred_det).
        replace u' with u'0 by (now eapply whred_det).
        assumption.
    (* Π at the universe *)
    - intros * HA IHA HB IHB u wu Hpre.
      destruct u ; try solve [no_conv].
      destruct (IHA u1) as [HAA|HAA] ; [now eapply termPiCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      destruct (IHB u2) as [HBB|HBB].
      1:{ eapply termPiCongAlg_prem1 ; tea.
        eapply termPiCongAlg_prem0 in Hpre as [].
        now eapply algo_conv_sound_tm. }
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* natural numbers at the universe *)
    - intros * wu Hpre.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* zero *)
    - intros * wu Hpre.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* successor *)
    - intros * Ht IHt u wu Hpre.
      destruct u ; try solve [no_conv].
      destruct (IHt u) as [Htu|Htu] ; [now eapply termSuccCongAlg_prem0|..].
      + left ; now constructor.
      + no_conv ; now apply Htu.
    (* empty type at the universe *)
    - intros * wu Hpre.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* functions, by η-expansion *)
    - intros * wf Hf IHf g wg Hpre.
      destruct (IHf (eta_expand g)) as [Hfg|Hfg] ; [now eapply termFunConvAlg_prem2|..].
      + left ; now constructor.
      + no_conv ; now apply Hfg.
    (* Σ at the universe *)
    - intros * HA IHA HB IHB u wu Hpre.
      destruct u ; try solve [no_conv].
      destruct (IHA u1) as [HAA|HAA] ; [now eapply termSigCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      destruct (IHB u2) as [HBB|HBB].
      1:{ eapply termSigCongAlg_prem1 ; tea.
        eapply termSigCongAlg_prem0 in Hpre as [].
        now eapply algo_conv_sound_tm. }
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* pairs, by their projections *)
    - intros * wp Hfst IHfst Hsnd IHsnd q wq Hpre.
      destruct (IHfst (tFst q)) as [Hf|Hf].
      1: now eapply termPairConvAlg_prem2.
      2: no_conv ; now apply Hf.
      destruct (IHsnd (tSnd q)) as [Hs|Hs].
      1:{ eapply termPairConvAlg_prem3 ; tea.
        eapply termPairConvAlg_prem2 in Hpre as [] ; tea.
        now eapply algo_conv_sound_tm. }
      + left ; now constructor.
      + no_conv ; now apply Hs.
    (* identity types at the universe *)
    - intros * HA IHA Hx IHx Hy IHy u wu Hpre.
      destruct u ; try solve [no_conv].
      destruct (IHA u1) as [HAA|HAA] ; [now eapply termIdCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      pose proof (termIdCongAlg_prem0 _ _ _ _ _ _ _ Hpre) as [].
      eapply algo_conv_sound_tm in HAA as HAA' ; tea.
      destruct (IHx u2) as [Hxx|Hxx] ; [now eapply termIdCongAlg_prem1|..].
      2: no_conv ; now apply Hxx.
      pose proof (termIdCongAlg_prem1 _ _ _ _ _ _ _ HAA' Hpre) as [].
      eapply algo_conv_sound_tm in Hxx as Hxx' ; tea.
      destruct (IHy u3) as [Hyy|Hyy] ; [now eapply termIdCongAlg_prem2|..].
      2: no_conv ; now apply Hyy.
      left ; now constructor.
    (* reflexivity *)
    - intros * wu Hpre.
      destruct u ; try solve [no_conv].
      left ; now constructor.
    (* neutrals at a positive type *)
    - intros * Hpos Hm IHm u wu Hpre.
      pose proof Hm as wm%dnf_whnf.
      destruct (IHm u) as [Hmu|Hmu] ; [now eapply termNeuConvAlg_prem0|..].
      + left ; now econstructor.
      + no_conv.
        all: try solve [inversion wm].
        apply Hmu.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
    (* variables *)
    - intros * Hin n0 Hpre.
      destruct n0 ; try solve [no_conv].
      destruct (Nat.eq_dec n n0) as [<-|Hn].
      + left ; now constructor.
      + no_conv ; now apply Hn.
    (* application *)
    - intros * Hn IHn Ht IHt n0 Hpre.
      destruct n0 ; try solve [no_conv].
      pose proof (neuAppCongAlg_prem0 _ _ _ _ _ Hpre) as [wn wn0].
      destruct (IHn n0_1 (wn, wn0)) as [Hnn|Hnn].
      2:{ no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_red_conv_ty _ _ _ _ _ Hn H) end. }
      destruct (IHt n0_2) as [Htu|Htu].
      1:{ eapply neuAppCongAlg_prem1 ; tea.
        now eapply algo_conv_sound in Hnn. }
      + left ; now econstructor.
      + no_conv ; apply Htu.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          eapply algo_conv_det in Hnn ; [|exact H] end.
        now inversion Hnn ; subst.
    (* the recursor *)
    - intros * Hn IHn HP IHP Hz IHz Hs IHs n0 Hpre.
      destruct n0 ; try solve [no_conv].
      pose proof (neuNatElimCong_prem0 _ _ _ _ _ _ _ _ _ Hpre) as [wn wn0].
      destruct (IHn n0_4 (wn, wn0)) as [Hnn|Hnn].
      2: no_conv ; now apply Hnn.
      eapply algo_conv_sound in Hnn as Hnn' ; tea.
      destruct (IHP n0_1) as [HPP|HPP] ; [now eapply neuNatElimCong_prem1|..].
      2: no_conv ; now apply HPP.
      pose proof (neuNatElimCong_prem1 _ _ _ _ _ _ _ _ _ Hnn' Hpre) as [].
      eapply algo_conv_sound_ty in HPP as HPP' ; tea.
      destruct (IHz n0_2) as [Hzz|Hzz] ; [now eapply neuNatElimCong_prem2|..].
      2: no_conv ; now apply Hzz.
      pose proof (neuNatElimCong_prem2 _ _ _ _ _ _ _ _ _ Hnn' HPP' Hpre) as [].
      eapply algo_conv_sound_tm in Hzz as Hzz' ; tea.
      destruct (IHs n0_3) as [Hss|Hss] ; [now eapply neuNatElimCong_prem3|..].
      2: no_conv ; now apply Hss.
      left ; now econstructor.
    (* the eliminator of the empty type *)
    - intros * He IHe HP IHP n0 Hpre.
      destruct n0 ; try solve [no_conv].
      pose proof (neuEmptyElimCong_prem0 _ _ _ _ _ Hpre) as [we we0].
      destruct (IHe n0_2 (we, we0)) as [Hee|Hee].
      2: no_conv ; now apply Hee.
      eapply algo_conv_sound in Hee as Hee' ; tea.
      destruct (IHP n0_1) as [HPP|HPP] ; [now eapply neuEmptyElimCong_prem1|..].
      2: no_conv ; now apply HPP.
      left ; now econstructor.
    (* first projection *)
    - intros * Hn IHn n0 Hpre.
      destruct n0 as [| | | | | | | | | | | | | p | | | | | ] ;
        try solve [no_conv].
      destruct (IHn p (neuFstCongAlg_prem0 _ _ _ Hpre)) as [Hnn|Hnn].
      + left ; now econstructor.
      + no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          pose proof (dneu_red_conv_ty _ _ _ _ _ Hn H) as Heq end.
        now inversion Heq ; subst.
    (* second projection *)
    - intros * Hn IHn n0 Hpre.
      destruct n0 as [| | | | | | | | | | | | | | p | | | | ] ;
        try solve [no_conv].
      destruct (IHn p (neuSndCongAlg_prem0 _ _ _ Hpre)) as [Hnn|Hnn].
      + left ; now econstructor.
      + no_conv ; apply Hnn.
        match goal with H : ConvNeuRedAlg _ _ _ _ |- _ =>
          pose proof (dneu_red_conv_ty _ _ _ _ _ Hn H) as Heq end.
        now inversion Heq ; subst.
    (* the eliminator of identity types, whose arguments are all compared
       by conversion *)
    - intros * HA IHA Hx IHx HP IHP Hhr IHhr Hy IHy He IHe n0 Hpre.
      destruct n0 ; try solve [no_conv].
      destruct (IHA n0_1) as [HAA|HAA] ; [now eapply neuIdElimCong_prem0|..].
      2: no_conv ; now apply HAA.
      pose proof (neuIdElimCong_prem0 _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre) as [].
      eapply algo_conv_sound_ty in HAA as HAA' ; tea.
      destruct (IHx n0_2) as [Hxx|Hxx] ; [now eapply neuIdElimCong_prem1|..].
      2: no_conv ; now apply Hxx.
      pose proof (neuIdElimCong_prem1 _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' Hpre) as [].
      eapply algo_conv_sound_tm in Hxx as Hxx' ; tea.
      destruct (IHP n0_3) as [HPP|HPP] ; [now eapply neuIdElimCong_prem2|..].
      2: no_conv ; now apply HPP.
      pose proof
        (neuIdElimCong_prem2 _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' Hxx' Hpre) as [].
      eapply algo_conv_sound_ty in HPP as HPP' ; tea.
      destruct (IHhr n0_4) as [Hhh|Hhh] ; [now eapply neuIdElimCong_prem3|..].
      2: no_conv ; now apply Hhh.
      destruct (IHy n0_5) as [Hyy|Hyy] ; [now eapply neuIdElimCong_prem4|..].
      2: no_conv ; now apply Hyy.
      pose proof (neuIdElimCong_prem4 _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' Hpre) as [].
      eapply algo_conv_sound_tm in Hyy as Hyy' ; tea.
      destruct (IHe n0_6) as [Hee|Hee] ; [now eapply neuIdElimCong_prem5|..].
      2: no_conv ; now apply Hee.
      left ; now econstructor.
    (* the witness of J's computation rule *)
    - intros * HA IHA Hx IHx HP IHP Hhr IHhr n0 Hpre.
      destruct n0 ; try solve [no_conv].
      destruct (IHA n0_1) as [HAA|HAA] ; [now eapply neuIdElimCompCong_prem0|..].
      2: no_conv ; now apply HAA.
      pose proof (neuIdElimCompCong_prem0 _ _ _ _ _ _ _ _ _ Hpre) as [].
      eapply algo_conv_sound_ty in HAA as HAA' ; tea.
      destruct (IHx n0_2) as [Hxx|Hxx] ; [now eapply neuIdElimCompCong_prem1|..].
      2: no_conv ; now apply Hxx.
      pose proof (neuIdElimCompCong_prem1 _ _ _ _ _ _ _ _ _ HAA' Hpre) as [].
      eapply algo_conv_sound_tm in Hxx as Hxx' ; tea.
      destruct (IHP n0_3) as [HPP|HPP] ; [now eapply neuIdElimCompCong_prem2|..].
      2: no_conv ; now apply HPP.
      destruct (IHhr n0_4) as [Hhh|Hhh].
      1:{ eapply neuIdElimCompCong_prem3 ; tea.
        pose proof (neuIdElimCompCong_prem2 _ _ _ _ _ _ _ _ _ HAA' Hxx' Hpre)
          as [].
        now eapply algo_conv_sound_ty. }
      2: no_conv ; now apply Hhh.
      left ; now econstructor.
    (* reduction of the type of a neutral *)
    - intros * Hm IHm HA wA' n Hpre.
      destruct (IHm n Hpre) as [Hmn|Hmn].
      + left ; now econstructor.
      + no_conv ; apply Hmn.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
    (* reduction of types *)
    - intros * HA Hnf IH B Hpre.
      destruct (ty_norm (snd Hpre)) as [B' HB wB].
      destruct (IH B' wB) as [Hc|Hc].
      1: now eapply typeConvRed_prem2.
      + left ; now econstructor.
      + right ; intros Hc' ; inversion Hc' ; subst ; refold.
        eapply dnf_whnf in Hnf.
        match goal with H : ConvTypeRedAlg _ _ _ |- _ =>
          pose proof H as [? ?]%algo_conv_wh end.
        apply Hc.
        replace A' with A'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        replace B' with B'0 by (eapply whred_det ; tea ; now apply isType_whnf).
        assumption.
    (* the universe *)
    - intros * wB Hpre.
      destruct B ; try solve [no_conv].
      destruct s ; left ; now constructor.
    (* Π *)
    - intros * HA IHA HB IHB B0 wB Hpre.
      destruct B0 ; try solve [no_conv].
      destruct (IHA B0_1) as [HAA|HAA] ; [now eapply typePiCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      destruct (IHB B0_2) as [HBB|HBB].
      1:{ eapply typePiCongAlg_prem1 ; tea.
        eapply typePiCongAlg_prem0 in Hpre as [].
        now eapply algo_conv_sound_ty. }
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* natural numbers *)
    - intros * wB Hpre.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    (* the empty type *)
    - intros * wB Hpre.
      destruct B ; try solve [no_conv].
      left ; now constructor.
    (* Σ *)
    - intros * HA IHA HB IHB B0 wB Hpre.
      destruct B0 ; try solve [no_conv].
      destruct (IHA B0_1) as [HAA|HAA] ; [now eapply typeSigCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      destruct (IHB B0_2) as [HBB|HBB].
      1:{ eapply typeSigCongAlg_prem1 ; tea.
        eapply typeSigCongAlg_prem0 in Hpre as [].
        now eapply algo_conv_sound_ty. }
      + left ; now constructor.
      + no_conv ; now apply HBB.
    (* identity types *)
    - intros * HA IHA Hx IHx Hy IHy B0 wB Hpre.
      destruct B0 ; try solve [no_conv].
      destruct (IHA B0_1) as [HAA|HAA] ; [now eapply typeIdCongAlg_prem0|..].
      2: no_conv ; now apply HAA.
      pose proof (typeIdCongAlg_prem0 _ _ _ _ _ _ _ Hpre) as [].
      eapply algo_conv_sound_ty in HAA as HAA' ; tea.
      destruct (IHx B0_2) as [Hxx|Hxx] ; [now eapply typeIdCongAlg_prem1|..].
      2: no_conv ; now apply Hxx.
      pose proof (typeIdCongAlg_prem1 _ _ _ _ _ _ _ HAA' Hpre) as [].
      eapply algo_conv_sound_tm in Hxx as Hxx' ; tea.
      destruct (IHy B0_3) as [Hyy|Hyy] ; [now eapply typeIdCongAlg_prem2|..].
      2: no_conv ; now apply Hyy.
      left ; now constructor.
    (* neutral types *)
    - intros * Hm IHm B wB Hpre.
      pose proof Hm as wm%dnf_whnf.
      destruct (whnf_can_whne B) as [Hcw _] ; destruct (Hcw wB) as [cB|nB].
      1:{ no_conv.
        all: try solve [inversion wm].
        now eapply can_whne_exclusive. }
      destruct (IHm B) as [HmB|HmB] ; [now eapply typeNeuConvAlg_prem2|..].
      + left ; now econstructor.
      + no_conv.
        all: try solve [inversion wm].
        apply HmB.
        match goal with H : ConvNeuAlg _ _ _ _ |- _ =>
          now erewrite <- (dneu_conv_ty _ _ _ _ _ Hm H) end.
  Defined. (* computes: a decider, run by reduction *)

End ConvDecision.
