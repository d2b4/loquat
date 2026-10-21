(** The premises of the cases of D5's stability under substitution
    (MLTTTarget.TypingProperties.Substitution): the predicates it
    proves, one for each judgment; the variable case; the contexts and
    lifted substitutions under the binders of the eliminators; and the
    tactics that close a rule's premises from the induction hypotheses.

    Source: Written here, as D3's
    MLTTUniverses.TypingProperties.Substitution states them before its
    induction, with one more equation for the branches of the
    eliminator of sums, whose motives are instantiated by injections.
    elimSuccHypTy_subst is adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/LogicalRelation/Introductions/Nat.v at
    commit 9ca549d.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.SubstitutionBasics, Stdlib.

    License: MIT; elimSuccHypTy_subst adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require Export SubstitutionBasics.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** The predicates proved by substitution, one for each judgment. *)

Definition SbTy (Γ : context) (A : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ]].
Definition SbTm (Γ : context) (A t : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : A[σ]].
Definition SbTyEq (Γ : context) (A B : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ] ≅ B[σ]].
Definition SbTmEq (Γ : context) (A t u : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] ≅ u[σ] : A[σ]].

Lemma sb_var {Γ Δ σ n decl} : in_ctx Γ n decl -> [Δ |-s σ : Γ] ->
  [Δ |- σ n : decl[σ]].
Proof.
  intros hin; revert Δ σ; induction hin; intros Δ σ hσ.
  all: inversion hσ; subst.
  - eapply typing_meta_conv; tea; now asimpl.
  - eapply typing_meta_conv.
    1: now eapply (IHhin _ (↑ >> σ)).
    now asimpl.
Qed.

Lemma elimSuccHypTy_subst {P} σ :
  elimSuccHypTy P[up_term_term σ] = (elimSuccHypTy P)[σ].
Proof.
  unfold elimSuccHypTy.
  cbn. rewrite shift_up_eq.
  erewrite liftSubstComm.
  rewrite up_liftSubst_eq.
  now rewrite wk1_ren.
  Unshelve. all: tea; constructor.
Qed.

Lemma sb_lift {Γ Δ A A' σ} : [Δ |- A'] -> [Δ |-s σ : Γ] -> A[σ] = A' ->
  [Δ,, A' |-s up_term_term σ : Γ,, A].
Proof. intros ?? <-; now eapply well_subst_lift. Qed.

(** The context of the motive of J, and the substitution lifted over it. *)

Lemma sb_idElim_ctx {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
  SbTm Γ A x ->
  [|- Δ,, A[σ],, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0)].
Proof.
  intros ?? ihA ihx.
  assert [Δ |- A[σ]] by now eapply ihA.
  assert [|- Δ,, A[σ]] by now constructor.
  constructor; tea.
  constructor.
  - now eapply typing_wk.
  - eapply typing_wk; tea; now eapply ihx.
  - rewrite wk1_ren_on; econstructor; tea; constructor.
Qed.

Lemma sb_idElim_subst {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
  SbTm Γ A x ->
  [Δ,, A[σ],, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) |-s
    up_term_term (up_term_term σ) : Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
Proof.
  intros ?? ihA ihx.
  pose proof (sb_idElim_ctx (Γ := Γ) (σ := σ) ltac:(tea) ltac:(tea) ihA ihx) as hctx.
  eapply sb_lift.
  - now eapply boundary_ctx_tip.
  - eapply sb_lift; tea.
    + now eapply ihA.
    + reflexivity.
  - rewrite !wk1_ren_on; now asimpl.
Qed.

(** Closing the premises of a rule from the induction hypotheses. *)

Ltac sb_ty :=
  first [ multimatch goal with H : _ |- _ => solve [ eapply H; eassumption ] end
        | now constructor
        | econstructor;
          multimatch goal with H : _ |- _ => solve [ eapply H; eassumption ] end ].

Ltac sb_bind :=
  first [ eapply sb_idElim_ctx; eassumption
        | eapply sb_idElim_subst; eassumption
        | constructor; [ eassumption | cbn; sb_ty ]
        | eapply sb_lift; [ sb_ty | eassumption | now asimpl ] ].

Ltac sb_eq :=
  first [ reflexivity | now asimpl | rewrite elimSuccHypTy_subst; cbn; reflexivity
        | now bsimpl | asimpl; now substify ].

Ltac sb_use H :=
  solve [ eapply H; eassumption
        | eapply H; sb_bind
        | eapply typing_meta_conv; [ eapply H; eassumption | sb_eq ]
        | eapply typing_meta_conv; [ eapply H; sb_bind | sb_eq ]
        | eapply convtm_meta_conv; [ eapply H; eassumption | sb_eq | sb_eq ]
        | eapply convtm_meta_conv; [ eapply H; sb_bind | sb_eq | sb_eq ] ].

Ltac sb_prem :=
  first [ eassumption | multimatch goal with H : _ |- _ => sb_use H end | sb_eq ].

Ltac sb C :=
  unfold SbTy, SbTm, SbTyEq, SbTmEq in *; intros; cbn in *;
  lazymatch goal with
  | |- [ _ |-[ de ] _ : _ ] => eapply typing_meta_conv; [ eapply C | ]
  | |- [ _ |-[ de ] _ ≅ _ : _ ] => eapply convtm_meta_conv; [ eapply C | | ]
  | _ => eapply C
  end;
  sb_prem.
