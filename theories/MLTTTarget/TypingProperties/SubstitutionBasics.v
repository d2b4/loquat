(** Well-typed substitutions of D5 under weakening and binders: a
    well-typed substitution stays well-typed when its target context is
    weakened or when it is lifted under a binder, and the identity and
    single substitutions are well-typed.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    lemmas subst_wk, well_subst_up and id_subst, which here need only
    weakening and not the stability under substitution they follow in
    that file. well_subst_lift and well_subst_single are written here.
    The file is D3's MLTTUniverses.TypingProperties.SubstitutionBasics,
    unchanged but for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

Lemma subst_wk (Γ Δ Δ' : context) (ρ : Δ' ≤ Δ) σ :
  [|- Δ'] ->
  [Δ |-s σ : Γ] ->
  [Δ' |-s σ⟨ρ⟩ : Γ].
Proof.
  intros ?.
  induction 1 as [|σ Γ A].
  1: now econstructor.
  econstructor.
  - asimpl ; cbn in * ; asimpl.
    eassumption.
  - asimpl ; cbn in * ; asimpl.
    unfold funcomp.
    eapply typing_meta_conv.
    1: eapply typing_wk ; eassumption.
    asimpl.
    reflexivity.
Qed.

Corollary well_subst_up (Γ Δ : context) A σ :
  [Δ |- A] ->
  [Δ |-s σ : Γ] ->
  [Δ ,, A |-s σ⟨↑⟩ : Γ].
Proof.
  intros HA Hσ.
  eapply subst_wk with (ρ := wk_step A wk_id) in Hσ.
  - eapply well_subst_ext ; [|eassumption].
    bsimpl.
    now reflexivity.
  - econstructor.
    all: gen_typing.
Qed.

(** A well-typed substitution lifted under a binder. *)
Lemma well_subst_lift (Γ Δ : context) A σ :
  [Δ |- A[σ]] ->
  [Δ |-s σ : Γ] ->
  [Δ ,, A[σ] |-s up_term_term σ : Γ ,, A].
Proof.
  intros HA Hσ.
  econstructor.
  - eapply well_subst_ext.
    2: now eapply well_subst_up.
    now bsimpl.
  - eapply typing_meta_conv.
    1: econstructor.
    2: econstructor.
    1: econstructor ; [gen_typing|tea].
    cbn ; now asimpl.
Qed.

Lemma id_subst (Γ : context) :
  [|- Γ] ->
  [Γ |-s tRel : Γ].
Proof.
  induction 1.
  all: econstructor.
  - eapply well_subst_ext.
    2: now eapply well_subst_up.
    now asimpl.
  - eapply typing_meta_conv.
    1: now do 2 econstructor.
    cbn ; now renamify.
Qed.

(** The substitution of one term for the last variable. *)
Lemma well_subst_single (Γ : context) A a :
  [|- Γ] ->
  [Γ |- a : A] ->
  [Γ |-s a.. : Γ ,, A].
Proof.
  intros HΓ Ha.
  econstructor.
  - eapply well_subst_ext.
    2: now eapply id_subst.
    now asimpl.
  - cbn; eapply typing_meta_conv; tea.
    now asimpl.
Qed.
