(** Reducible types and terms of D5 normalise: the relation gives a
    typed reduction of each side to a weak-head normal form, and typed
    reduction is untyped reduction at every instance of the generic
    interface ([redty_sound], [redtm_sound]). The relation is in
    [Prop] and normalisation in [Type], so it comes out under
    [inhabited].

    Source: Written here, following the escape lemma of
    MLTTTarget.LogicalRelation.Escape, by the same cases on the
    relation. LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024) derives normalisation from a
    second instance of the interface instead (D2's
    TypingProperties/NormalisationInstance.v), which D5's decoding
    rules rule out: [convty_el] would need the decoding of every
    normalising term to normalise, and [tEl tZero] does not.

    The file is D3's MLTTUniverses.LogicalRelation.Normalising, with
    the cases of unit, booleans and sums added.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.TypingProperties.NormalisationDefinition, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition.

Section Normalising.
  Context `{GenericTypingProperties}.

  (** ** Helpers *)

  (** A type or term with a typed reduction to a weak-head normal form
      normalises. *)
  Lemma redty_norm {Γ A A'} :
    [Γ |- A :⤳*: A'] -> whnf A' -> normalising A.
  Proof. intros h hnf; exists A'; [exact (redty_sound (tyr_wf_red h))|exact hnf]. Qed.

  Lemma redtm_norm {Γ A t t'} :
    [Γ |- t :⤳*: t' : A] -> whnf t' -> normalising t.
  Proof. intros h hnf; exists t'; [exact (redtm_sound (tmr_wf_red h))|exact hnf]. Qed.

  Lemma redtm_norm2 {Γ A t u t' u'} :
    [Γ |- t :⤳*: t' : A] -> [Γ |- u :⤳*: u' : A] -> whnf t' × whnf u' ->
    inhabited (normalising t × normalising u).
  Proof.
    intros ht hu [wt wu]; constructor; split; eapply redtm_norm; eassumption.
  Qed.

  (** Both sides of a neutral conversion are neutral. *)
  Lemma convneu_whnf {Γ A t u} : [Γ |- t ~ u : A] -> whnf t × whnf u.
  Proof.
    intros h; split; apply whnf_whne; [exact (convneu_whne h)|].
    eapply convneu_whne; symmetry; exact h.
  Qed.

  (** ** Normalisation *)

  (** Reducibly convertible types normalise: each case of the relation
      reduces them to a universe, a decoding of a neutral that is not
      a lift, or a type former. *)
  Lemma LR_norm {l rec Γ A B R} :
    LR l rec Γ A B R -> inhabited (normalising A × normalising B).
  Proof.
    intros h; destruct h as [????[j ? redA redB]
      |????[nL nR redA redB liftL liftR kL neL kR neR eqn]
      |????[???? redA redB] ??|????[???? redA redB] ??|???? [redA redB]
      |???? [redA redB]|???? [?????? redA redB] ?|???? [redA redB] ?
      |???? [redA redB] ?|???? [???? redA redB ?] ?????].
    all: constructor; split;
      [eapply redty_norm; [exact redA|]|eapply redty_norm; [exact redB|]].
    all: try (apply whnf_whne; constructor;
      [eapply convneu_whne; eassumption|assumption]).
    all: constructor.
  Qed.

  (** Reducibly equal terms normalise: each case of the relation
      reduces them to a code, a neutral, or a term in weak-head normal
      form of the type's former. The predicates on the normal forms
      are in [Prop], so their cases are taken under [inhabited]. *)
  Lemma LR_norm_tm {l rec Γ A B R t u} :
    LR l rec Γ A B R -> R t u -> inhabited (normalising t × normalising u).
  Proof.
    intros h hR; destruct h as [????[j ? redA redB] hE
      |????[nL nR redA redB liftL liftR kL neL kR neR eqn] hE
      |???? ΠA ?? ?? hE|???? ΣA ?? ?? hE|???? [redA] hE|???? [redA] hE
      |???? IA RT ???? hE|???? UA hE|???? BA hE|???? SA RL RR ?? hE].
    all: apply hE in hR; cbn in *.
    - destruct (URedTmEq_code hR) as [[te redt codet] [ue redu codeu] _].
      exact (redtm_norm2 redt redu (isCode_whnf _ codet, isCode_whnf _ codeu)).
    - destruct hR as [tL tR redt redu htu].
      exact (redtm_norm2 redt redu (convneu_whnf htu)).
    - destruct hR as [nfL nfR redt redu funL funR ??].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct funL, funR;
        constructor; split; first [solve [constructor]
          | apply whnf_whne; eapply convneu_whne; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [nfL nfR redt redu pairL pairR ???].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct pairL, pairR;
        constructor; split; first [solve [constructor]
          | apply whnf_whne; eapply convneu_whne; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [?? nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct prop;
        constructor; first [solve [split; constructor] | eapply convneu_whnf; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [nfL nfR redt redu ?? htu].
      exact (redtm_norm2 redt redu (convneu_whnf htu)).
    - destruct hR as [nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct prop;
        constructor; first [solve [split; constructor] | eapply convneu_whnf; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [nfL nfR redt redu unitL unitR].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct unitL, unitR;
        constructor; split; first [solve [constructor]
          | apply whnf_whne; eapply convneu_whne; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct prop;
        constructor; first [solve [split; constructor] | eapply convneu_whnf; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
    - destruct hR as [nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL × whnf nfR)) by (destruct prop;
        constructor; first [solve [split; constructor] | eapply convneu_whnf; eassumption]).
      destruct w as [w]; exact (redtm_norm2 redt redu w).
  Qed.

  (** The same at the relation of each level. *)
  Lemma RedTyEq_norm {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> inhabited (normalising A × normalising B).
  Proof. intros [R h]; exact (LR_norm h). Qed.

  Lemma RedTmEq_norm {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> inhabited (normalising t × normalising u).
  Proof. intros [R [h hR]]; exact (LR_norm_tm h hR). Qed.

End Normalising.
