(** Closure of C1c's computability predicates for closed terms and
    types (ClosedComputability.v, ClosedTypes.v) under judgmental
    equality: a computable term is computable at every type equal to its
    own; a term judgmentally equal to a computable one, at a computable
    type, is computable; and a type equal to a computable type is
    computable.

    Source: Written here, following C1c's OpenConversion.v and
    OpenTypeConv.v, whose closures for open terms and types these
    restate for closed ones, without renamings, and through them Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3:
    invariance under forced equality of types (Lemma 3.8 (1)(a),
    p. 10), here under judgmental equality, with no computability of
    the second type asked, and the Expansion Lemma (Lemma 3.11, p. 13),
    for which closure under judgmental equality stands. The closure of
    computable types under judgmental equality has no counterpart in
    the paper, whose forced equality of types presupposes both types
    computable (p. 7). Departures, as in OpenConversion.v: conversion is
    by induction on the sum of the sizes of the two types, and closure
    under judgmental equality asks the type to be computable.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPiSigma Require Export ClosedTypes Presupposition.
From Loquat.CartesianPiSigma Require Import Functionality ContextLaws.
Import ListNotations.

(** * Conversion of terms *)

Lemma ccomp_conv_n n A B u :
  ty_size A + ty_size B < n -> ty_eq [] [] A B -> ccomp A u -> ccomp B u.
Proof.
  revert A B u; induction n as [|n IH]; intros A B u Hn HAB Hu; [lia |].
  pose proof (T_conv _ _ _ _ _ (ccomp_typed _ _ Hu) HAB) as Hs.
  destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh]; [exfalso; exact (consistent Hc) |].
  destruct A as [| A1 A2 | A1 A2 | A a0 a1], B as [| B1 B2 | B1 B2 | B b0 b1];
    try (exfalso; exact Hh); cbn [ty_size] in Hn.
  - exact Hu.
  - rewrite ccomp_pi in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho a Ha; pose proof (ty_eq_dsubst rho _ _ _ HAB) as E; cbn [map ty_dsubst] in E.
    destruct (pi_eq_inv _ _ _ _ _ _ consistent E) as [E1 E2].
    assert (Ha' : ccomp (ty_dsubst rho A1) a).
    { refine (IH _ _ _ _ (TE_sym _ _ _ _ E1) Ha); rewrite ?ty_size_dsubst; lia. }
    refine (IH _ _ _ _ (E2 a (C_nil _) (ccomp_typed _ _ Ha')) (H _ _ Ha'));
      rewrite ?ty_size_subst1, ?ty_size_dsubst; lia.
  - rewrite ccomp_sigma in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho; destruct (H rho) as [H1 H2].
    pose proof (ty_eq_dsubst rho _ _ _ HAB) as E; cbn [map ty_dsubst] in E.
    destruct (sigma_eq_inv _ _ _ _ _ _ consistent E) as [E1 E2].
    split.
    + refine (IH _ _ _ _ E1 H1); rewrite ?ty_size_dsubst; lia.
    + refine (IH _ _ _ _ (E2 _ (C_nil _) (ccomp_typed _ _ H1)) H2);
        rewrite ?ty_size_subst1, ?ty_size_dsubst; lia.
  - rewrite ccomp_path in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho r; destruct Hh as (HA & _).
    refine (IH _ _ _ _ _ (H rho r)); [rewrite ?ty_size_dsubst; lia |].
    exact (ty_eq_dsubst (dscons r rho) _ _ _ HA).
Qed.

(** Invariance under judgmental equality of types. *)
Theorem ccomp_conv A B u : ty_eq [] [] A B -> ccomp A u -> ccomp B u.
Proof. apply ccomp_conv_n with (n := S (ty_size A + ty_size B)); lia. Qed.

(** * Judgmental equality of terms *)

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma. *)
Theorem ccomp_tm_eq A u v :
  ccompty A -> ccomp A u -> tm_eq [] [] u v A -> has_ty [] [] v A -> ccomp A v.
Proof.
  revert u v; induction A as [A IH] using ty_size_ind; intros u v HA Hu Huv Hv.
  destruct A as [| A B | A B | B a0 a1].
  - rewrite ccomp_bool in *; destruct Hu as [_ (c & Hc & Huc)]; split; [exact Hv |].
    exists c; split; [exact Hc |].
    apply E_trans with u; [apply E_sym, Huv | exact Huc].
  - rewrite ccompty_pi in HA; destruct HA as (_ & HF).
    rewrite ccomp_pi in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho a Ha; destruct (HF rho) as (_ & HF2 & _).
    pose proof (ccomp_typed _ _ Ha) as Ha'.
    apply (IH (ty_subst1 a (ty_dsubst rho B))) with (app (tm_dsubst rho u) a).
    + rewrite ty_size_subst1, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 a Ha).
    + exact (Hu _ a Ha).
    + eapply E_app; [exact (tm_eq_dsubst rho _ _ _ _ Huv) | exact (E_refl _ _ _ _ Ha')].
    + eapply T_app; [exact (has_ty_dsubst rho _ _ _ Hv) | exact Ha'].
  - rewrite ccompty_sigma in HA; destruct HA as (_ & HF).
    rewrite ccomp_sigma in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho; destruct (Hu rho) as [H1 H2]; destruct (HF rho) as (HF1 & HF2 & HF3).
    pose proof (tm_eq_dsubst rho _ _ _ _ Huv) as Huv'.
    pose proof (has_ty_dsubst rho _ _ _ Hv) as Hv'.
    assert (Hf : ccomp (ty_dsubst rho A) (fst (tm_dsubst rho v))).
    { apply (IH (ty_dsubst rho A)) with (fst (tm_dsubst rho u));
        [rewrite ty_size_dsubst; cbn [ty_size]; lia | exact HF1 | exact H1
        | eapply E_fst; exact Huv' | eapply T_fst; exact Hv']. }
    split; [exact Hf |].
    assert (E : ty_eq [] [] (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
                  (ty_subst1 (fst (tm_dsubst rho v)) (ty_dsubst rho B))).
    { apply HF3; [exact H1 | exact Hf | eapply E_fst; exact Huv']. }
    apply (ccomp_conv _ _ _ E).
    apply (IH (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B)))
      with (snd (tm_dsubst rho u)).
    + rewrite ty_size_subst1, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 _ H1).
    + exact H2.
    + eapply E_snd; exact Huv'.
    + eapply T_conv; [eapply T_snd; exact Hv' | exact (TE_sym _ _ _ _ E)].
  - rewrite ccompty_path in HA; destruct HA as (_ & HL & _).
    rewrite ccomp_path in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; cbn [ty_size]; lia.
    + apply HL.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [exact (tm_eq_dsubst rho _ _ _ _ Huv) |].
      apply Entailment.E_refl.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hv).
Qed.

(** * Conversion of types *)

(** Two families equal at every stage, the second well formed: if the
    first is computable, so is the second, given conversion at smaller
    sizes. *)
Lemma ccompfam_conv n A1 A2 B1 B2 :
  (forall A B, ty_size A + ty_size B < n -> ty_eq [] [] A B -> ccompty A -> ccompty B) ->
  ty_size A1 + ty_size B1 < n -> ty_size A2 + ty_size B2 < n ->
  (forall rho,
     fam_eq [] [] (ty_dsubst rho A1) (ty_dsubst rho A2) (ty_dsubst rho B1) (ty_dsubst rho B2) /\
     wf_ty [] [ty_dsubst rho B1] (ty_dsubst rho B2)) ->
  ccompfam A1 A2 -> ccompfam B1 B2.
Proof.
  intros IH H1 H2 Hst HA rho.
  destruct (Hst rho) as ((E1 & E2) & HB2); destruct (HA rho) as (F1 & F2 & _).
  split; [| split].
  - refine (IH _ _ _ E1 F1); rewrite ?ty_size_dsubst; lia.
  - intros a Ha; pose proof (ccomp_conv _ _ _ (TE_sym _ _ _ _ E1) Ha) as Ha'.
    refine (IH _ _ _ (E2 a (C_nil _) (ccomp_typed _ _ Ha')) (F2 a Ha'));
      rewrite ?ty_size_subst1, ?ty_size_dsubst; lia.
  - intros a a' Ha _ Haa'.
    exact (ty_eq_subst1_arg _ _ _ _ _ _ (C_nil _) HB2 (ccomp_typed _ _ Ha) Haa').
Qed.

Lemma ccompty_conv_n n A B :
  ty_size A + ty_size B < n -> ty_eq [] [] A B -> ccompty A -> ccompty B.
Proof.
  revert A B; induction n as [|n IH]; intros A B Hn HAB HA; [lia |].
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ HAB)) as HB.
  destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh]; [exfalso; exact (consistent Hc) |].
  destruct A as [| A1 A2 | A1 A2 | A a0 a1], B as [| B1 B2 | B1 B2 | B b0 b1];
    try (exfalso; exact Hh); cbn [ty_size] in Hn.
  - exact HA.
  - rewrite ccompty_pi in *; destruct HA as (_ & H); split; [exact HB |].
    refine (ccompfam_conv n _ _ _ _ IH _ _ _ H); [lia | lia |].
    intros rho; pose proof (ty_eq_dsubst rho _ _ _ HAB) as E; cbn [map ty_dsubst] in E.
    split; [exact (pi_eq_inv _ _ _ _ _ _ consistent E) |].
    exact (proj2 (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
  - rewrite ccompty_sigma in *; destruct HA as (_ & H); split; [exact HB |].
    refine (ccompfam_conv n _ _ _ _ IH _ _ _ H); [lia | lia |].
    intros rho; pose proof (ty_eq_dsubst rho _ _ _ HAB) as E; cbn [map ty_dsubst] in E.
    split; [exact (sigma_eq_inv _ _ _ _ _ _ consistent E) |].
    exact (proj2 (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
  - rewrite ccompty_path in *; destruct HA as (_ & HL & H0 & H1).
    destruct Hh as (EL & E0 & E1).
    destruct (wf_path_inv _ _ _ _ _ HB) as (_ & Hb0 & Hb1).
    (* The line, at every stage. *)
    assert (HL' : forall rho r, ccompty (ty_dsubst (dscons r rho) B)).
    { intros rho r; refine (IH _ _ _ _ (HL rho r)); [rewrite !ty_size_dsubst; lia |].
      exact (ty_eq_dsubst (dscons r rho) _ _ _ EL). }
    (* An endpoint: converted along the line, then along its equality. *)
    assert (He : forall e c c', ccomp (ty_dsubst1 e A) c ->
                 tm_eq [] [] c c' (ty_dsubst1 e A) -> has_ty [] [] c' (ty_dsubst1 e B) ->
                 ccomp (ty_dsubst1 e B) c').
    { intros e c c' Hc Hcc' Hc'; pose proof (ty_eq_dsubst1 _ _ _ _ e EL) as Ee.
      apply ccomp_tm_eq with c; [exact (HL' dvar e) | exact (ccomp_conv _ _ _ Ee Hc) | | exact Hc'].
      exact (E_conv _ _ _ _ _ _ Hcc' Ee). }
    split; [exact HB | split; [exact HL' | split]].
    + exact (He d0 a0 b0 H0 E0 Hb0).
    + exact (He d1 a1 b1 H1 E1 Hb1).
Qed.

Theorem ccompty_conv A B : ty_eq [] [] A B -> ccompty A -> ccompty B.
Proof. apply ccompty_conv_n with (n := S (ty_size A + ty_size B)); lia. Qed.

(** * Examples *)

(** [true], at a type [bool] reached by a trivial equality, is
    computable. *)
Example ccomp_true_conv : ccomp TBool ttrue.
Proof. exact (ccomp_conv _ _ _ (TE_refl _ _ _ (W_bool _ _ (C_nil _))) ccomp_true). Qed.
