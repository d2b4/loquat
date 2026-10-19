(** Soundness of the untyped algorithmic conversion of the MLTT core:
    between well-formed types or terms of a common type, an untyped
    conversion implies the declarative one, and between well-typed
    neutrals a declarative neutral conversion at some type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/UntypedConvSoundness.v at commit 9ca549d, its
    section UConvSound, without the Σ and identity cases; the closed
    corollaries are written here.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction, MLTT.UntypedConversion,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.WhClassification, MLTT.TypingProperties.ConvCtx,
    MLTT.TypingProperties.NeutralConv,
    MLTT.TypingProperties.NeutralConvPER,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.Algorithmic.ConvInvariants, MLTT.Algorithmic.ConvInvariantsElim,
    MLTT.Algorithmic.ConvInvariantsTerm, MLTT.Algorithmic.UConvInvariants.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction UntypedConversion.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  WhClassification ConvCtx NeutralConv NeutralConvPER DeclarativeInstance
  Substitution TypeConstructors.
From Loquat.MLTT.Algorithmic Require Import ConvInvariants ConvInvariantsElim
  ConvInvariantsTerm UConvInvariants.

Import DeclarativeTypingProperties.

Set Universe Polymorphism.

Section UConvSound.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma uconv_sound_decl :
    UAlgoConvInductionConcl
      (fun t u =>
        (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[de] t ≅ u]) ×
        (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[de] t ≅ u : A]))
      (fun t u =>
        (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[de] t ≅ u]) ×
        (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[de] t ≅ u : A]))
      (fun m n =>
        forall Γ, well_typed Γ m × well_typed Γ n ->
        ∑ A, [Γ |-[de] m ~ n : A]).
  Proof.
    apply UAlgoConvInduction.
    (* reduction *)
    - intros * Ht Hu Ht' [Hty Htm].
      split.
      + intros * [Hconcl]%dup.
        eapply typeConvRed_prem2 in Hconcl ; tea.
        now eapply typeConvRed_concl ; eauto.
      + intros * [Hconcl]%dup.
        eapply termConvRed_prem3 in Hconcl ; tea.
        2: reflexivity.
        eapply termConvRed_concl ; eauto.
        reflexivity.
    (* the universe *)
    - split.
      + now econstructor.
      + intros * [[? [[] ]]%termGen' _].
    (* Π *)
    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typePiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, typePiCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.
      + intros * [Hconcl [[Hty]%dup]]%dup.
        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        econstructor ; tea.
        eapply termPiCongAlg_concl.
        2: eapply IHB_tm, termPiCongAlg_prem1.
        1-2: eapply IHA_tm, termPiCongAlg_prem0.
        all: split ; now eapply ty_conv.
    (* natural numbers *)
    - split.
      1: now constructor.
      intros * [].
      now constructor.
    (* zero *)
    - split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [].
        now constructor.
    (* successor *)
    - intros * ? [? IH].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconcl [Hty]]%dup.
        eapply termGen' in Hty as (?&[->]&?) ; tea.
        econstructor ; tea.
        eapply termSuccCongAlg_concl.
        1: eapply IH, termSuccCongAlg_prem0.
        all: split ; now eapply ty_conv.
    (* the empty type *)
    - split.
      1: now econstructor.
      intros * [].
      now constructor.
    (* two abstractions *)
    - intros * ? [].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconv]%dup.
        eapply LamCongUAlg_prem0 in Hconv as (?&[]).
        eapply LamCongUAlg_concl ; eauto.
    (* an abstraction and a neutral *)
    - intros * ?? [].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconv]%dup.
        eapply LamNeUAlg_prem0 in Hconv as (?&[]).
        eapply LamNeUAlg_concl ; eauto.
    (* a neutral and an abstraction *)
    - intros * ?? [].
      split.
      + intros * [_ Hz%type_isType].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconv]%dup.
        eapply NeLamUAlg_prem0 in Hconv as (?&[]).
        eapply NeLamUAlg_concl ; eauto.
    (* neutrals *)
    - intros * Hconv IH.
      split.
      + intros * [Hconcl]%dup.
        eapply algo_uconv_wh in Hconv as [].
        eapply typeNeuConvAlg_prem2 in Hconcl ; tea.
        edestruct IH ; tea.
        now eapply typeNeuConvAlg_concl.
      + intros * [Hconcl []]%dup.
        edestruct IH.
        1: split ; now eexists.
        econstructor.
        1: now eapply conv_neu_sound.
        now eapply conv_neu_typing.
    (* variables *)
    - intros * [[[? (?&[? []]&?)%termGen']]]%dup.
      eexists.
      now eapply neuVarConvAlg_concl.
    (* application *)
    - intros * Hconv IHm ? [_ IHt] * [Hconcl]%dup.
      eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IHm in Hpre0 as [? [Hpost0]%dup].
      eapply AppCongUAlg_bridge in Hpost0 as (?&?&[? [Hpre1]%dup]); tea.
      eapply neuAppCongAlg_prem1, IHt in Hpre1 ; eauto.
      eexists.
      now eapply neuAppCongAlg_concl.
    (* the recursor *)
    - intros * ? IH ? [IHP] ? [_ IHz] ? [_ IHs] ? [Hconcl]%dup.
      eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply NatElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuNatElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply neuNatElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHz in Hpre2 as [Hpos2]%dup ; eauto.
      eapply neuNatElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
      eapply IHs in Hpre3 as Hpos3 ; eauto.
      eexists.
      now eapply neuNatElimCong_concl.
    (* the eliminator of the empty type *)
    - intros * ? IH ? [IHP] ? [Hconcl]%dup.
      eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply EmptyElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuEmptyElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eexists.
      now eapply neuEmptyElimCong_concl.
  Qed.

End UConvSound.

(** ** Closed soundness *)

Corollary uconv_ty_sound_closed Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [A ≅ B] -> [Γ |-[de] A ≅ B].
Proof.
  intros HA HB Hc.
  now eapply uconv_sound_decl in Hc.
Qed.

Corollary uconv_tm_sound_closed Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [t ≅ u] -> [Γ |-[de] t ≅ u : A].
Proof.
  intros Ht Hu Hc.
  now eapply uconv_sound_decl in Hc.
Qed.
