(** Stability of the declarative judgments of D2-W under
    context conversion, with extra premises on the contexts, and the
    well-formedness of the type of the successor case of the recursor.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    sections Stability and ElimSuccHyp.

    _stability, _convCtxSym, _convCtxTrans, _in_ctx_conv_r and
    _in_ctx_conv_l are instances of LibLogRel's SubstStability, where
    their proofs are, generic over the terms; the last three, with
    premises on the contexts, serve TypingProperties.ConvCtx.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition
  SubstConsequences.
From Loquat.LibLogRel Require SubstStability.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** Stability and symmetry with redundant hypothesis on the well-formed contexts *)

Section Stability.

  Context `{!TypingSubst de}.

  (** The library's hypotheses at the declarative rules and the
      substitution theorem. *)
  Local Notation h_var := (fun _ _ _ wfΓ hin => wfVar wfΓ hin).
  Local Notation h_refl := (fun _ _ h => TypeRefl h).
  Local Notation h_ty := (fun _ _ _ _ wfΔ hσ h => ty_subst wfΔ hσ h).
  Local Notation h_tm := (fun _ _ _ _ _ wfΔ hσ h => tm_subst wfΔ hσ h).
  Local Notation h_tyeq :=
    (fun _ _ _ _ _ wfΔ hσ h => ty_conv_subst wfΔ (subst_refl _ _ _ hσ) h).
  Local Notation h_tmeq :=
    (fun _ _ _ _ _ _ wfΔ hσ h => tm_conv_subst wfΔ (subst_refl _ _ _ hσ) h).
  Local Notation Stab X := (X h_var SubstConsequences.h_cons h_refl h_ty h_tm
    h_tyeq h_tmeq).
  Local Notation Basic X := (X h_var SubstConsequences.h_cons h_refl).

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter.
    - intros; exact I.
    - intros * h; exact (Stab SubstStability.stability_ty h).
    - intros * h; exact (Stab SubstStability.stability_tm h).
    - intros * h; exact (Stab SubstStability.stability_tyeq h).
    - intros * h; exact (Stab SubstStability.stability_tmeq h).
  Qed.

  Definition _convCtxSym {Γ Δ} : [|- Δ] -> [|- Γ] -> [|- Δ ≅ Γ] -> [|- Γ ≅ Δ].
  Proof. exact (Stab SubstStability.conv_ctx_sym). Qed.

  (** Transitivity of context conversion and the variables of convertible
      contexts, with redundant hypotheses on the well-formed contexts. *)
  Lemma _convCtxTrans {Γ1 Γ2 Γ3} : [|- Γ1] -> [|- Γ1 ≅ Γ2] -> [|- Γ2 ≅ Γ3] -> [|- Γ1 ≅ Γ3].
  Proof. exact (Stab SubstStability.conv_ctx_trans). Qed.

  Lemma _in_ctx_conv_r {Γ' Γ n decl} : [|- Γ'] -> [|- Γ' ≅ Γ] -> in_ctx Γ n decl ->
    ∑ decl', (in_ctx Γ' n decl') × [Γ' |- decl' ≅ decl].
  Proof. exact (Basic SubstStability.in_ctx_conv_r). Qed.

  Lemma _in_ctx_conv_l {Γ' Γ n decl'} : [|- Γ'] -> [|- Γ] -> [|- Γ' ≅ Γ] -> in_ctx Γ' n decl' ->
    ∑ decl, (in_ctx Γ n decl) × [Γ' |- decl' ≅ decl].
  Proof. exact (Stab SubstStability.in_ctx_conv_l). Qed.

End Stability.

Section ElimSuccHyp.

  Context `{!TypingSubst de}.

  Lemma elimSuccHypTy_ty Γ P :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ |-[ de ] elimSuccHypTy P].
  Proof.
    intros HΓ HP.
    unfold elimSuccHypTy.
    econstructor.
    1: now econstructor.
    eapply wft_simple_arr.
    1: now eapply HP.
    eapply ty_subst ; eauto.
    1: boundary.
    econstructor.
    - bsimpl.
      eapply well_subst_ext.
      2: eapply well_subst_up.
      3: eapply id_subst ; tea.
      2: now econstructor.
      now bsimpl.
    - cbn.
      econstructor.
      eapply typing_meta_conv.
      1: now do 2 econstructor ; tea ; econstructor.
      reflexivity.
  Qed.

  Lemma elimSuccHypTy_conv Γ P P' :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ,, tNat |- P ≅ P' ] ->
    [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
  Proof.
    intros.
    unfold elimSuccHypTy.
    constructor.
    2: constructor.
    1-2: now constructor.
    eapply convty_simple_arr; tea.
    eapply typing_substmap1; tea.
    do 2 constructor; refine (wfVar _ (in_here _ _)).
    constructor; boundary.
  Qed.

End ElimSuccHyp.
