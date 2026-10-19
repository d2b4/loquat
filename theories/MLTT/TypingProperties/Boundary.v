(** Boundary lemmas for the declarative judgments of the MLTT core: the
    type of a typed term is well-formed, and so are both sides of a
    conversion, which needs stability under substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    section Boundary and the lemmas after it up to conv_ctx_refl_l,
    without the Σ and identity cases.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.WeakDeclarativeInstance,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.SubstConsequences,
    MLTT.TypingProperties.Stability, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition
  SubstConsequences Stability.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Boundary lemmas *)
(**  From a judgment we can derive well formation of its boundary, eg
  from [Γ |- t : A] we can deduce [Γ |- A]. *)
Section Boundary.
  Context `{!TypingSubst de}.

  Lemma in_ctx_wf Γ n decl :
    [|- Γ] ->
    in_ctx Γ n decl ->
    [Γ |- decl].
  Proof.
    intros HΓ Hin.
    induction Hin.
    - inversion HΓ ; subst ; cbn in * ; refold.
      renToWk.
      now apply typing_wk.
    - inversion HΓ ; subst ; cbn in * ; refold.
      renToWk.
      now eapply typing_wk.
  Qed.

  Lemma boundary : WfDeclInductionConcl
    (fun _ => True) (fun _ _ => True)
    (fun Γ A t => [Γ |- A])
    (fun Γ A B => [Γ |- A] × [Γ |- B])
    (fun Γ A t u => [× [Γ |- A], [Γ |- t : A] & [Γ |- u : A]]).
  Proof.
    apply WfDeclInduction.
    all: try easy.
    - intros.
      now eapply in_ctx_wf.
    - intros.
      now econstructor.
    - intros.
      now eapply typing_subst1, prod_ty_inv.
    - intros; gen_typing.
    - intros; gen_typing.
    - intros.
      now eapply typing_subst1.
    - intros; gen_typing.
    - intros.
      now eapply typing_subst1.
    - intros * ? _ ? [] ? [].
      split.
      all: constructor ; tea.
      eapply _stability1.
      3: now symmetry.
      all: eassumption.
    - intros * ? [].
      split.
      all: now econstructor.
    - intros.
      split.
      + now eapply typing_subst1.
      + econstructor ; tea.
        now econstructor.
      + now eapply typing_subst1.
    - intros * ? _ ? [] ? [].
      split.
      + easy.
      + now econstructor.
      + econstructor ; tea.
        eapply _stability1.
        4: eassumption.
        all: econstructor ; tea.
        now symmetry.
    - intros * ? [] ? [].
      split.
      + eapply typing_subst1.
        1: eassumption.
        now eapply prod_ty_inv.
      + now econstructor.
      + econstructor.
        1: now econstructor.
        eapply typing_subst1.
        1: now symmetry.
        econstructor.
        now eapply prod_ty_inv.
    - intros * ? _ ? [] ? [] ? [].
      split.
      all: econstructor ; tea.
      + econstructor ; tea.
        eapply _stability1 ; [..|eassumption] ; eauto.
        now symmetry.
      + symmetry.
        econstructor ; eauto.
        now econstructor.
      + econstructor ; tea.
        eapply _stability1 ; [..|eassumption] ; eauto.
        now symmetry.
      + symmetry.
        econstructor ; eauto.
        now econstructor.
    - intros * ? ? ; split ; eauto.
      econstructor.
      1: now eapply prod_ty_inv.
      eapply typing_eta ; tea.
      all: now eapply prod_ty_inv.
    - intros * ? [] ; split ; gen_typing.
    - intros * ? [] ? [] ? [] ? []; split.
      + now eapply typing_subst1.
      + gen_typing.
      + eapply ty_conv.
        assert [Γ |-[de] tNat ≅ tNat] by now constructor.
        1: eapply ty_natElim; tea; eapply ty_conv; tea.
        * eapply typing_subst1; tea; do 2 constructor; boundary.
        * eapply elimSuccHypTy_conv ; tea.
          now boundary.
        * symmetry; now eapply typing_subst1.
    - intros **; split; tea.
      eapply ty_natElim; tea; constructor; boundary.
    - intros **.
      assert [Γ |- tSucc n : tNat] by now constructor.
      assert [Γ |- P[(tSucc n)..]] by now eapply typing_subst1.
      split; tea.
      2: eapply ty_simple_app.
      1,5: now eapply ty_natElim.
      2: tea.
      1: now eapply typing_subst1.
      replace (arr _ _) with (arr P P[tSucc (tRel 0)]⇑)[n..] by now bsimpl.
      eapply ty_app; tea.
    - intros * ? [] ? []; split.
      + now eapply typing_subst1.
      + gen_typing.
      + eapply ty_conv.
        assert [Γ |-[de] tEmpty ≅ tEmpty] by now constructor.
        1: eapply ty_emptyElim; tea; eapply ty_conv; tea.
        * symmetry; now eapply typing_subst1.
    - intros * ? [] ? [].
      split ; gen_typing.
    - intros * ? [].
      eauto.
  Qed.

  Corollary boundary_tm Γ A t : [Γ |- t : A] -> [Γ |- A].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_ty_conv_l Γ A B : [Γ |- A ≅ B] -> [Γ |- A].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_ty_conv_r Γ A B : [Γ |- A ≅ B] -> [Γ |- B].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_red_ty_r Γ A B : [Γ |- A ⤳* B] -> [Γ |- B].
  Proof.
    now intros ?%RedConvTyC%boundary.
  Qed.

  Corollary boundary_tm_conv_l Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- t : A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_tm_conv_r Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- u : A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_tm_conv_ty Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_red_tm_r Γ A t u : [Γ |- t ⤳* u : A] -> [Γ |- u : A].
  Proof.
    now intros []%RedConvTeC%boundary.
  Qed.

  Corollary boundary_red_tm_ty Γ A t u : [Γ |- t ⤳* u : A] -> [Γ |- A].
  Proof.
    now intros []%RedConvTeC%boundary.
  Qed.

End Boundary.

#[export] Hint Resolve
boundary_tm boundary_ty_conv_l boundary_ty_conv_r
boundary_tm_conv_l boundary_tm_conv_r boundary_tm_conv_ty
boundary_red_tm_l boundary_red_tm_r boundary_red_tm_ty
boundary_red_ty_r : boundary.

Lemma boundary_ctx_conv_l `{!TypingSubst de} (Γ Δ : context) :
  [ |- Γ ≅ Δ] ->
  [|- Γ].
Proof.
  destruct 1.
  all: econstructor ; boundary.
Qed.

#[export] Hint Resolve boundary_ctx_conv_l : boundary.

Corollary conv_ctx_refl_l `{!TypingSubst de} (Γ Δ : context) :
[ |- Γ ≅ Δ] ->
[|- Γ ≅ Γ].
Proof.
  intros.
  eapply ctx_refl ; boundary.
Qed.
