(** Completeness of the untyped algorithmic conversion of the MLTT
    core: between well-typed sides, a typed algorithmic conversion is an
    untyped one, and so is a declarative conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/UntypedTypedConv.v at commit 9ca549d, its
    section TypedToUntyped, without the Σ and identity cases; the
    closed corollaries are written here.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances,
    MLTT.UntypedConversion, MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.WhClassification,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.TypingProperties.Boundary, MLTT.Algorithmic.BundledInstances,
    MLTT.Algorithmic.BundledConv, MLTT.Algorithmic.ConvCompleteness,
    MLTT.Algorithmic.UConvStrengthening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances UntypedConversion.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance WhClassification Substitution TypeConstructors
  Boundary.
From Loquat.MLTT.Algorithmic Require Import BundledInstances BundledConv
  ConvCompleteness UConvStrengthening.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  AlgorithmicTypingData BundledTypingData.

Set Universe Polymorphism.

(** ** Typed algorithmic conversion implies untyped conversion *)

Section TypedToUntyped.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  (** The neutral comparison that η-expansion produces strengthens to
      one of the functions. *)
  Lemma whne_app_inv f g :
    [tApp f⟨↑⟩ (tRel 0) ~ tApp g⟨↑⟩ (tRel 0)] ->
    [f ~ g].
  Proof.
    inversion 1 ; subst.
    unshelve eapply algo_uconv_str.
    6: eassumption.
    3: unshelve eapply wk1 ; tea ; exact ε.
    all: now bsimpl.
  Qed.

  Let PTyEq (Γ : context) (A B : term) :=
    [A ≅ B] × (whne A -> whne B -> [A ~ B]).
  Let PTyRedEq (Γ : context) (A B : term) :=
    [A ≅h B] × (whne A -> whne B -> [A ~ B]).
  Let PNeEq (Γ : context) (A t u : term) := [t ~ u].
  Let PNeRedEq (Γ : context) (A t u : term) := [t ~ u].
  Let PTmEq (Γ : context) (A t u : term) :=
    [t ≅ u] × (whne t -> whne u -> [t ~ u]).
  Let PTmRedEq (Γ : context) (A t u : term) :=
    [t ≅h u] × (whne t -> whne u -> [t ~ u]).

  Theorem bundled_conv_uconv :
    BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction ; cbn in *.
    all: try solve [
      intros ; prod_hyp_splitter ;
      now econstructor |
      intros ; prod_hyp_splitter ;
      split ; [now econstructor|..] ;
      intros ;
      repeat match goal with
        | H : [_ ⤳* _] |- _ => eapply red_whne in H ; [..|eassumption] end ;
      now subst |
      intros ; prod_hyp_splitter ;
      split ; [now econstructor|..] ;
      intros Hne ; now inversion Hne].
    - intros ; now prod_hyp_splitter.
    (* comparison of two functions *)
    - intros * whf whg ? [[IHconv IHne]] [Hf Hg].
      eapply fun_isFun in Hf ; tea.
      eapply fun_isFun in Hg ; tea.
      destruct Hf, Hg.
      + split.
        2: intros Hne ; inversion Hne.
        econstructor.
        inversion IHconv ; subst.
        econstructor ; tea.
        all: eapply eta_expand_beta_inv ; tea.
        all: now eapply algo_uconv_wh in H2 as [].
      + split.
        2: intros Hne ; inversion Hne.
        econstructor ; tea.
        inversion IHconv ; subst.
        econstructor ; tea.
        eapply eta_expand_beta_inv ; tea.
        now eapply algo_uconv_wh in H2 as [].
      + split.
        2: intros ? Hne ; inversion Hne.
        econstructor ; tea.
        inversion IHconv ; subst.
        econstructor ; tea.
        eapply eta_expand_beta_inv ; tea.
        now eapply algo_uconv_wh in H2 as [].
      + split.
        1: econstructor.
        2: intros _ _.
        all: eapply whne_app_inv, IHne ; econstructor ; now eapply whne_ren.
  Qed.

End TypedToUntyped.

(** ** Closed completeness *)

Corollary uconv_ty_complete_closed Γ A B :
  [Γ |-[de] A ≅ B] -> [A ≅ B].
Proof.
  intros Hconv.
  destruct bundled_conv_uconv as [Hty _].
  eapply Hty.
  split.
  - now eapply wfc_convty.
  - now eapply boundary_ty_conv_l.
  - now eapply boundary_ty_conv_r.
  - now eapply algo_conv_ty_complete_closed.
Qed.

Corollary uconv_tm_complete_closed Γ A t u :
  [Γ |-[de] t ≅ u : A] -> [t ≅ u].
Proof.
  intros Hconv.
  destruct bundled_conv_uconv as (_ & _ & _ & _ & Htm & _).
  eapply Htm.
  split.
  - now eapply wfc_convtm.
  - now eapply boundary_tm_conv_ty.
  - now eapply boundary_tm_conv_l.
  - now eapply boundary_tm_conv_r.
  - now eapply algo_conv_tm_complete_closed.
Qed.
