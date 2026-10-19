(** Invariants for the comparison of untyped conversion with typed
    algorithmic conversion in the MLTT core: the abstraction rules of
    untyped conversion at a type reduced to a Π type, and typed
    algorithmic comparison of neutrals at any type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    the lemmas LamCongUAlg_prem0_red, LamNeUAlg_prem0_red and
    NeLamUAlg_prem0_red of theories/Algorithmic/UntypedConvSoundness.v,
    and the section NeutralConversion of
    theories/Algorithmic/UntypedTypedConv.v.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction, MLTT.AlgorithmicJudgments,
    MLTT.AlgorithmicInstances, MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.SubstConsequences,
    MLTT.TypingProperties.Stability, MLTT.TypingProperties.Boundary,
    MLTT.TypingProperties.ConvCtx, MLTT.TypingProperties.TypeInjectivity,
    MLTT.TypingProperties.NeutralConv,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.Algorithmic.BundledInstances, MLTT.Algorithmic.ConvSoundness,
    MLTT.Algorithmic.ConvProperties, MLTT.Algorithmic.ConvConvAlgo.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx
  TypeInjectivity
  NeutralConv DeclarativeInstance.
From Loquat.MLTT.Algorithmic Require Import BundledInstances ConvSoundness
  ConvProperties ConvConvAlgo.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

Set Universe Polymorphism.

(** ** Abstractions at a reduced type *)

Section PremisePreserveRed.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!TypeReductionComplete de}.

  Lemma LamCongUAlg_prem0_red Γ T A t A' t' :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    ∑ A'' B, [× [T ⤳* tProd A'' B], [Γ ,, A'' |-[de] t : B] & [Γ ,, A'' |-[de] t' : B]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' [? [[B' [->]] Hconv']]%termGen'].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    edestruct prod_ty_inj.
    {
     etransitivity ; tea.
     now eapply RedConvTyC.
    }
    do 2 eexists ; split.
    - now eapply redty_sound.
    - now econstructor ; [eapply stability1|..] ; cycle 1.
    - now econstructor ; [eapply stability1|..].
  Qed.

  Lemma LamNeUAlg_prem0_red Γ T A t n' :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] n' : T] ->
    ∑ A'' B, [× [T ⤳* tProd A'' B], [Γ ,, A'' |- t : B] & [Γ ,, A'' |- eta_expand n' : B]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' Hn].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    do 2 eexists ; split.
    - now eapply redty_sound.
    - now econstructor ; [eapply stability1 |..].
    - eapply typing_eta' ; econstructor ; tea.
      now eapply RedConvTyC.
  Qed.

  Lemma NeLamUAlg_prem0_red Γ T n A' t' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    ∑ A'' B, [× [T ⤳* tProd A'' B], [Γ ,, A'' |- eta_expand n : B] & [Γ ,, A'' |- t' : B]].
  Proof.
    intros [Hn [? [[B [->]] Hconv]]%termGen'].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    do 2 eexists ; split.
    - now eapply redty_sound.
    - eapply typing_eta' ; econstructor ; tea.
      now eapply RedConvTyC.
    - now econstructor ; [eapply stability1 | ..].
  Qed.

End PremisePreserveRed.

(** ** Typed algorithmic comparison of neutrals at any type *)

(** A neutral comparison is a conversion at every type of the neutrals.
    The proof goes through soundness and completeness of algorithmic
    conversion; some form of normalisation is unavoidable, since at a
    type without normal form a variable is related to itself as a
    neutral but not as a normal form. *)

Section NeutralConversion.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!TypeReductionComplete de} `{!ConvImplies de al}.

  Lemma ne_conv_conv (Γ : context) (A A' m n : term) :
    [Γ |-[de] A] ->
    isType A ->
    well_typed Γ m ->
    well_typed Γ n ->
    [Γ |-[al] m ~ n ▹ A'] ->
    [Γ |-[de] A' ≅ A] ->
    [Γ |-[al] m ≅h n : A].
  Proof.
    intros * ???? [[]%algo_conv_wh Hconv]%dup ? ; tea.
    eapply algo_conv_sound in Hconv as [Hconv%conv_neu_sound]%dup ; tea.
    eapply tm_conv_compl, algo_conv_conv in Hconv ; cycle 1.
    - eapply ctx_refl ; boundary.
    - eassumption.
    - boundary.
    - boundary.
    - destruct Hconv as [??????? hA hm hn] ; subst ; refold.
      eapply red_whnf in hA as -> ; [| gen_typing].
      eapply red_whnf in hm as -> ; [| gen_typing].
      eapply red_whnf in hn as -> ; [| gen_typing].
      assumption.
  Qed.

  Lemma conv_wh_conv_red (Γ : context) (A A' m n : term) :
    [A ⤳* A'] ->
    whnf A' ->
    whnf m ->
    whnf n ->
    [Γ |-[al] m ≅ n : A] ->
    [Γ |-[al] m ≅h n : A'].
  Proof.
    intros hred hA hm hn hconv.
    destruct hconv as [??????? redA ?? hconv] ; refold.
    eapply red_whnf in hm, hn ; tea ; subst.
    eapply whred_det in redA ; tea ; subst.
    2: now eapply algo_conv_wh in hconv as [] ; gen_typing.
    eassumption.
  Qed.

End NeutralConversion.
