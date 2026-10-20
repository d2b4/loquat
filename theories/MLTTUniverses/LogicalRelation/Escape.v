(** Escape for D3's logical relation: reducibly convertible types are
    well-formed and convertible, and reducibly equal terms are well-typed
    and convertible. The relation is in [Prop] and the judgments in
    [Set], so the judgments come out under [inhabited].

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Escape.v at commit 9ca549d, its escape and
    escapeEqTerm, proved here by cases on the relation without its
    access to weak-head normal forms.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.

Section Escape.
  Context `{GenericTypingProperties}.

  (** ** Helpers *)

  (** Types that reduce to convertible types, and terms that reduce to
      convertible terms at a self-convertible type, are well-formed or
      well-typed and convertible. *)
  Lemma escape_red_ty {Γ A B A' B'} :
    [Γ |- A :⤳*: A'] -> [Γ |- B :⤳*: B'] -> [Γ |- A' ≅ B'] ->
    TypeConvWf Γ A B.
  Proof.
    intros ha hb hc; constructor;
      [eapply tyr_wf_l; eassumption | eapply tyr_wf_l; eassumption
      | eapply convty_wfexp; eassumption].
  Qed.

  Lemma escape_red_tm {Γ A A' t u nt nu} :
    [Γ |- A :⤳*: A'] -> [Γ |- A' ≅ A'] ->
    [Γ |- t :⤳*: nt : A'] -> [Γ |- u :⤳*: nu : A'] ->
    [Γ |- nt ≅ nu : A'] ->
    TermConvWf Γ A t u.
  Proof.
    intros hA hA' ht hu htu; constructor.
    1,2: eapply ty_exp; [eapply tmr_wf_l; eassumption | apply hA].
    eapply convtm_wfexp; eassumption.
  Qed.

  (** ** Escape *)

  (** Escape holds at any level and for any relation of the lower
      levels, since no case looks into them. *)
  Lemma escape {l rec Γ A B R} :
    LR l rec Γ A B R -> inhabited (TypeConvWf Γ A B).
  Proof.
    intros h; destruct h as [????[j ? redA redB]
      |????[nL nR redA redB liftL liftR k eqn]
      |????[] ??|????[] ??|???? []|???? []|???? [] ?].
    all: constructor; cbn in *.
    1: eapply escape_red_ty;
      [exact redA|exact redB|eapply convty_uni, wfc_wft, tyr_wf_l, redA].
    1: eapply escape_red_ty; [exact redA|exact redB|];
      eapply convty_el, convtm_convneu; [constructor|exact eqn].
    (* Π, Σ and identity types: their reducibility has the conversion. *)
    1,2,5: eapply escape_red_ty; eassumption.
    - eapply escape_red_ty; [eassumption|eassumption|].
      eapply convty_nat; eapply wfc_wft, tyr_wf_l; eassumption.
    - eapply escape_red_ty; [eassumption|eassumption|].
      eapply convty_empty; eapply wfc_wft, tyr_wf_l; eassumption.
  Qed.

  Lemma escapeTm {l rec Γ A B R t u} :
    LR l rec Γ A B R -> R t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    intros h hR; destruct h as [????[j ? redA redB] hE
      |????[nL nR redA redB liftL liftR k eqn] hE
      |???? ΠA ?? ?? hE|???? ΣA ?? ?? hE|???? [redA] hE|???? [redA] hE
      |???? IA RT ???? hE].
    all: apply hE in hR; cbn in *.
    - destruct hR as [[te redt] [ue redu] htu]; cbn in *; constructor.
      eapply escape_red_tm; [exact redA
        |eapply convty_uni, wfc_wft, tyr_wf_l, redA
        |exact redt|exact redu|exact htu].
    - destruct hR as [tL tR redt redu htu]; constructor.
      eapply escape_red_tm; [exact redA| |exact redt|exact redu|].
      + eapply convty_el, convtm_convneu; [constructor|].
        etransitivity; [exact eqn|symmetry; exact eqn].
      + eapply convtm_convneu; [|exact htu]; do 2 constructor;
          [eapply convneu_whne; exact eqn|exact liftL].
    - destruct hR as [nfL nfR redt redu ?? htu]; constructor.
      eapply escape_red_tm;
        [exact (redL _ _ _ _ ΠA)| |exact redt|exact redu|exact htu].
      etransitivity; [exact (eq _ _ _ _ ΠA)|symmetry; exact (eq _ _ _ _ ΠA)].
    - destruct hR as [nfL nfR redt redu ?? htu]; constructor.
      eapply escape_red_tm;
        [exact (redL _ _ _ _ ΣA)| |exact redt|exact redu|exact htu].
      etransitivity; [exact (eq _ _ _ _ ΣA)|symmetry; exact (eq _ _ _ _ ΣA)].
    - destruct hR as [?? nfL nfR redt redu htu]; constructor.
      eapply escape_red_tm; [exact redA| |exact redt|exact redu|exact htu].
      eapply convty_nat; eapply wfc_wft, tyr_wf_l; eassumption.
    - destruct hR as [nfL nfR redt redu ?? htu]; constructor.
      eapply escape_red_tm; [exact redA| |exact redt|exact redu|].
      + eapply convty_empty; eapply wfc_wft, tyr_wf_l; eassumption.
      + eapply convtm_convneu; [constructor|exact htu].
    - destruct hR as [nfL nfR redt redu htu]; constructor.
      eapply escape_red_tm;
        [exact (IdRedTy_redL _ _ _ IA)| |exact redt|exact redu|exact htu].
      etransitivity;
        [exact (IdRedTy_eq _ _ _ IA)|symmetry; exact (IdRedTy_eq _ _ _ IA)].
  Qed.

  (** The same at the relation of each level. *)
  Lemma escape_RedTyEq {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> inhabited (TypeConvWf Γ A B).
  Proof. intros [R h]; exact (escape h). Qed.

  Lemma escape_RedTmEq {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> inhabited (TermConvWf Γ A t u).
  Proof. intros [R [h hR]]; exact (escapeTm h hR). Qed.

End Escape.
