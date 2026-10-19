(** The translation of D2-W into D2 preserves every declarative
    judgment.

    Source: Written here.

    System: MLTTSigmaId_WeakJ_to_MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.Context,
    MLTTSigmaId_WeakJ.DeclarativeTyping, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    MLTTSigmaId.DeclarativeTyping, MLTTSigmaId.DeclarativeInstances,
    MLTTSigmaId.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.SubstConsequences,
    MLTTSigmaId.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ_to_MLTTSigmaId.Syntax.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Context.
From Loquat.MLTTSigmaId_WeakJ Require DeclarativeTyping DeclarativeInduction.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Import WeakDeclarativeInstance
  Boundary SubstConsequences Substitution.
From Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId Require Import Syntax.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

Module WC := Loquat.MLTTSigmaId_WeakJ.Syntax.Context.
Module WI := Loquat.MLTTSigmaId_WeakJ.DeclarativeInduction.

Lemma tr_in_ctx (Γ : WC.context) n d : in_ctx Γ n d -> in_ctx (tr_ctx Γ) n (tr d).
Proof.
  induction 1; cbn; rewrite tr_ren; now constructor.
Qed.

(** The type of [tIdElimComp], translated, is convertible to the type of
    reflexivity at its last argument, by J's computation rule in D2. *)
Lemma idElimComp_ty_refl Γ A x P hr :
  [Γ |- A] -> [Γ |- x : A] ->
  [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
  [Γ |- hr : P[tRefl A x .: x..]] ->
  [Γ |- tId P[tRefl A x .: x..] hr hr ≅
    tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr].
Proof.
  intros.
  eapply TypeIdCong.
  - now eapply TypeRefl, boundary_tm.
  - eapply TermSym, TermIdElimRefl; tea.
    all: first [now eapply TypeRefl | now eapply TermRefl].
  - now eapply TermRefl.
Qed.

(** Every rule of D2-W is sent to the rule of D2 with its name, but for
    the two rules of [tIdElimComp], which become reflexivity and its
    congruence, retyped by J's computation rule. *)
Theorem tr_typing : WI.WfDeclInductionConcl
  (fun Γ => [|- tr_ctx Γ])
  (fun Γ A => [tr_ctx Γ |- tr A])
  (fun Γ A t => [tr_ctx Γ |- tr t : tr A])
  (fun Γ A B => [tr_ctx Γ |- tr A ≅ tr B])
  (fun Γ A t u => [tr_ctx Γ |- tr t ≅ tr u : tr A]).
Proof.
  apply WI.WfDeclInduction; intros.
  all: rewrite ?tr_subst1, ?tr_subst2, ?tr_elimSuccHypTy, ?tr_shift, ?tr_wk1 in *.
  all: cbn - [elimSuccHypTy] in *.
  all: rewrite ?tr_subst1, ?tr_subst2, ?tr_shift, ?tr_wk1 in *.
  all: try now (econstructor; eauto using tr_in_ctx).
  - eapply wfTermConv; [eapply wfTermRefl; [now eapply boundary_tm|eassumption]|].
    now eapply idElimComp_ty_refl.
  - cbn in *.
    eapply TermConv.
    + eapply TermReflCong; [|eassumption].
      eapply (typing_subst2 (Γ := tr_ctx Γ) (A := tr A)
        (B := tId (tr A)⟨@wk1 (tr_ctx Γ) (tr A)⟩ (tr x)⟨@wk1 (tr_ctx Γ) (tr A)⟩ (tRel 0))).
      * gen_typing.
      * eassumption.
      * cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
        now eapply TermReflCong.
      * eassumption.
    + eapply idElimComp_ty_refl; tea.
      * now eapply boundary_ty_conv_l.
      * now eapply boundary_tm_conv_l.
Qed.
