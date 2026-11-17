(** Consequences of the stability of the declarative judgments of D2-W
    under substitution: reflexivity of context conversion, weakening
    and identity substitutions, substitution of one and of two terms,
    and context conversion of one type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    section MoreSubst.

    well_subst_up, id_subst and subst_refl are instances of
    LibLogRel's SubstBasics, ctx_refl, conv_well_subst1, _stability1
    and _conv_well_subst of LibLogRel's SubstStability, and
    typing_subst1, typing_substmap1, scons2_well_subst and
    typing_subst2 of LibLogRel's SubstSingle, where their proofs are,
    generic over the terms.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.LibLogRel Require SubstBasics SubstStability SubstSingle.

(** Many lemmas in this file, prefixed by an underscore, have extraneous premises, which we cannot remove immediately because of circular dependencies. The stronger version which one wants to use is the one without underscore. *)

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

Section MoreSubst.

  Context `{!TypingSubst de}.

  (** The library's hypotheses at the declarative rules. *)
  Local Notation h_var := (fun _ _ _ wfΓ hin => wfVar wfΓ hin).
  Local Lemma h_cons Γ A : [|- Γ ,, A] -> [|- Γ] × [Γ |- A].
  Proof. intros h; inversion h; split; assumption. Qed.

  Corollary well_subst_up (Γ Δ : context) A σ :
    [Δ |- A] ->
    [Δ |-s σ : Γ] ->
    [Δ ,, A |-s σ⟨↑⟩ : Γ].
  Proof. exact (SubstBasics.well_subst_up A σ). Qed.

  Lemma id_subst (Γ : context) :
    [|- Γ] ->
    [Γ |-s tRel : Γ].
  Proof. exact (SubstBasics.id_subst h_var h_cons). Qed.

  Lemma subst_refl (Γ Δ : context) σ :
    [Γ |-s σ : Δ] ->
    [Γ |-s σ ≅ σ : Δ].
  Proof. exact (SubstBasics.subst_refl (fun _ _ _ h => TermRefl h)). Qed.

  (** The library's further hypotheses: type reflexivity and the
      substitution theorem. *)
  Local Notation h_refl := (fun _ _ h => TypeRefl h).
  Local Notation h_ty := (fun _ _ _ _ wfΔ hσ h => ty_subst wfΔ hσ h).
  Local Notation h_tm := (fun _ _ _ _ _ wfΔ hσ h => tm_subst wfΔ hσ h).
  Local Notation h_tyeq :=
    (fun _ _ _ _ _ wfΔ hσ h => ty_conv_subst wfΔ (subst_refl _ _ _ hσ) h).
  Local Notation h_tmeq :=
    (fun _ _ _ _ _ _ wfΔ hσ h => tm_conv_subst wfΔ (subst_refl _ _ _ hσ) h).
  Local Notation Stab X := (X h_var h_cons h_refl h_ty h_tm h_tyeq h_tmeq).
  Local Notation Basic X := (X h_var h_cons h_refl).

  (** And for SubstSingle, term reflexivity and the substitution
      theorem at convertible substitutions. *)
  Local Notation h_tmrefl := (fun _ _ _ h => TermRefl h).
  Local Notation h_tyc := (fun _ _ _ _ _ _ wfΔ hσ h => ty_conv_subst wfΔ hσ h).
  Local Notation h_tmc :=
    (fun _ _ _ _ _ _ _ wfΔ hσ h => tm_conv_subst wfΔ hσ h).
  Local Notation Sing X := (X h_var h_tmrefl h_cons h_ty h_tm h_tyc h_tmc).

  Lemma ctx_refl Γ :
    [|- Γ] ->
    [|- Γ ≅ Γ].
  Proof. exact (Basic SubstStability.ctx_refl). Qed.

  Theorem typing_subst1 Γ T :
  (forall (t : term), [Γ |- t : T] ->
    forall (A : term), [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall (t : term), [Γ |- t : T] ->
    forall (A u : term), [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A B : term), [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t'..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t'..] : A[t..]]).
  Proof. exact (Sing SubstSingle.typing_subst1 Γ T). Qed.

  Theorem typing_substmap1 Γ T :
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A : term), [Γ,, T |- A] ->
      [Γ,, T |- A[t]⇑]) ×
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A u : term), [Γ,, T |- u : A] ->
      [Γ,, T |- u[t]⇑ : A[t]⇑]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A B : term), [Γ,, T |- A ≅ B] ->
      [Γ,, T |- A[t]⇑ ≅ B[t']⇑]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] ->
      [Γ,, T |- u[t]⇑ ≅ v[t']⇑ : A[t]⇑]).
  Proof. exact (Sing SubstSingle.typing_substmap1 Γ T). Qed.

  Lemma scons2_well_subst {Γ A B} :
    (forall a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ |-s (b .: a ..) : (Γ ,, A),, B])
    × (forall a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ |-s (b .: a..) ≅ (b' .: a'..) : (Γ ,, A),, B]).
  Proof. exact (SubstSingle.scons2_well_subst h_var h_tmrefl h_cons). Qed.

  Lemma typing_subst2 {Γ A B} :
    [|- Γ] ->
    (forall P a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ,, A,, B |- P] -> [Γ |- P[b .: a ..]])
    × (forall P P' a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ,, A ,, B |- P ≅ P'] -> [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
  Proof.
    exact (SubstSingle.typing_subst2 h_var h_tmrefl h_cons h_ty h_tyc).
  Qed.

  Lemma conv_well_subst1 (Γ : context) A A' :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    [Γ,, A |-s tRel : Γ,, A'].
  Proof. intros hA _; exact (Basic SubstStability.conv_well_subst1 hA). Qed.

  Theorem _stability1 (Γ : context) A A' :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
    × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
    × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
    × (forall (T t u : term),
          [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
  Proof. intros hA _; exact (Stab SubstStability.stability1 hA). Qed.

  Lemma _conv_well_subst (Γ Δ : context) :
    [|- Γ] ->
    [ |- Γ ≅ Δ] ->
    [Γ |-s tRel : Δ].
  Proof. exact (Basic SubstStability.conv_well_subst). Qed.

End MoreSubst.
