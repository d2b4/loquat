(** Readback and eventual definedness in C2's completeness model at a
    Glue type, from the same at its [T] and its base (NbeGlue.v states
    them at one type). Where its cofibration holds, a Glue type reads
    back as its [T], with one fuel more. Off it, an element reads back
    as [glue] of its [unglue]'s readback at the base, the cofibration
    written by its faces (Domain.v's [ccanon]); equal Glue closures
    hold at the same later stages ([cteq], NbePer.v), so their
    cofibrations have the same faces, and their [unglue]s interchange,
    so their bases read back alike.

    Source: Written here, for C2, after C1c's NbeGlueSigma.v
    (CartesianPiSigma), whose readback and definedness at [Σ] go
    through the components as these go through the base; and after
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 7 (p. 9), whose normal form of an
    element of a Glue type holds the [unglue]'s normal form at the
    base. CartesianInterval's Faces.v gives the canonical form of a
    cofibration ([faces_iff]).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeGlue, CartesianInterval.Faces,
    CartesianInterval.Semantics, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Semantics Decision.
From Loquat.CartesianGlue Require Export NbeGlue.
Import ListNotations.

(** * Cofibrations written by their faces *)

Lemma sat_dvar_csubst tau a : Semantics.sat dvar (csubst tau a) <-> Semantics.sat tau a.
Proof. rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n; apply dsubst_id. Qed.

(** A cofibration holds at a later stage when that stage satisfies its
    instance. *)
Lemma decide_stage_sat a sigma delta :
  decide [] (csubst (dcomp sigma delta) a) = true <-> Semantics.sat sigma (csubst delta a).
Proof.
  rewrite Semantics.sat_csubst; change (fun n => dsubst sigma (delta n)) with (dcomp sigma delta).
  rewrite <- sat_dvar_csubst; split; [| apply sat_dvar_decide].
  intros H; apply (entails_sound _ _ (decide_sound _ _ H)); intros c [].
Qed.

(** Cofibrations that hold at the same later stages are written alike. *)
Lemma ccanon_agree a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ccanon (csubst delta a) = ccanon (csubst delta' a').
Proof.
  intros H; unfold ccanon; f_equal; apply faces_iff; intros sigma.
  rewrite <- !decide_stage_sat, H; reflexivity.
Qed.

(** * Readback at a Glue type *)

Lemma cteq_glue_on a T f B rho delta A' rho' delta' : decide [] (csubst delta a) = true ->
  cteq (TGlue a T f B) rho delta A' rho' delta' -> cteq T rho delta A' rho' delta'.
Proof. intros E; simpl; destruct (ty_head A' delta'); rewrite E; exact (fun H => H). Qed.

(** Where the cofibration holds, readback is at [T], with one fuel
    more. *)
Lemma crb_glue_on a T f B rho delta c t : cereg rho -> creg c ->
  decide [] (csubst delta a) = true -> crb T rho delta c t -> crb (TGlue a T f B) rho delta c t.
Proof.
  intros G Rc E (m & Hm); exists (S m); simpl; rewrite E.
  apply (readback_up m m _ (cat rho m) _ _ (c m)); [lia | intros k; apply (proj1 (G k)); lia
    | apply (proj1 Rc); lia | exact Hm].
Qed.

(** Off the cofibration, readback is [glue] of the readback of the
    [unglue] at the base. *)
Lemma crb_glue_off a T f B rho delta c u : cereg rho -> creg c ->
  decide [] (csubst delta a) = false ->
  crb B rho delta (cunglue a rho delta (ceval f rho delta) c) u ->
  crb (TGlue a T f B) rho delta c (glue (ccanon (csubst delta a)) abort u).
Proof.
  intros G Rc E (m & Hm); exists (S m); simpl; rewrite E.
  assert (Hr : env_le (cat rho m) (cat rho (S m))) by (intros k; apply (proj1 (G k)); lia).
  unfold cunglue, ceval in Hm.
  rewrite (readback_up m m B (cat rho m) (cat rho (S m)) delta
    (vunglue_at m a (cat rho m) delta (eval m f (cat rho m) delta) (c m))
    (vunglue_at m a (cat rho (S m)) delta (eval m f (cat rho (S m)) delta) (c (S m)))
    u (le_n m) Hr);
    [reflexivity | | exact Hm].
  apply (proj1 (proj2 (fuel_mono m m (le_n m)))); [exact Hr | apply seq_refl | |].
  - apply (proj1 (fuel_mono m m (le_n m))); [exact Hr | apply seq_refl].
  - apply (proj1 Rc); lia.
Qed.

Lemma crb_glue a T f B : crb_at T -> crb_at B -> crb_at (TGlue a T f B).
Proof.
  intros IT IB; apply crb_at_head.
  intros rho delta A' rho' delta' c c' Hh Gr Gr' Te P.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & Rc').
  destruct (decide [] (csubst delta a)) eqn:E.
  - pose proof (cteq_glue_on _ _ _ _ _ _ _ _ _ E Te) as TT.
    assert (PT : cper T rho delta c c') by (simpl in P; rewrite E in P; exact (proj2 (proj2 P))).
    destruct (IT _ _ _ _ _ _ _ Gr Gr' TT PT) as (t & Ht & Ht').
    exists t; split; [exact (crb_glue_on _ _ _ _ _ _ _ _ Gr Rc E Ht) | exact Ht'].
  - destruct A' as [| | | | a' T' f' B'];
      try (simpl in Te; rewrite E in Te; contradiction).
    pose proof (ty_head_off _ _ _ _ _ _ Hh) as E'.
    simpl in Te; rewrite E', E in Te.
    destruct Te as (Ed & TB & _ & _ & _ & _ & I1 & _).
    simpl in P; rewrite E in P; destruct P as (_ & _ & PB & PT).
    destruct (IB _ _ _ _ _ _ _ Gr Gr' TB (I1 c c' Rc Rc' PB PT)) as (u & Hu & Hu').
    exists (glue (ccanon (csubst delta a)) abort u); split;
      [| rewrite (ccanon_agree _ _ _ _ Ed)]; apply crb_glue_off; assumption.
Qed.

(** * Definedness at a Glue type *)

Lemma cdef_glue a T f B : cdef_at T -> cdef_at B -> cdef_at (TGlue a T f B).
Proof.
  intros DT DB rho delta c c' Gr Te P sigma.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  destruct (decide [] (csubst delta a)) eqn:E.
  - assert (TT : cteq T rho delta T rho delta).
    { apply (proj2 (cteq_head_r _ _ _ _ _ _)); rewrite <- ty_head_idem.
      apply (proj1 (cteq_head_r _ _ _ _ _ _)).
      pose proof (proj1 (cteq_head_r _ _ _ _ _ _) (cteq_glue_on _ _ _ _ _ _ _ _ _ E Te)) as H.
      simpl in H; rewrite E in H; exact H. }
    simpl in P; rewrite E in P; exact (DT _ _ _ _ Gr TT (proj2 (proj2 P)) sigma).
  - simpl in Te, P; rewrite E in Te, P.
    destruct Te as (_ & TB & _ & TTs & _).
    destruct P as (_ & _ & PB & PT).
    destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
    + destruct (DT _ _ _ _ (cereg_shift _ _ Gr) (TTs sigma Es) (PT sigma Es) dvar) as (m & Hm).
      exists m; intros E0; apply Hm.
      pose proof (proj2 Rc m sigma (dcomp dvar sigma) (seq_sym _ _ (dcomp_id_l sigma))) as H.
      rewrite E0 in H; simpl in H; unfold comp_shift, vshift; rewrite H; reflexivity.
    + destruct (DB _ _ _ _ Gr TB PB sigma) as ([| m] & Hm); [contradiction |].
      exists (S m); intros E0; apply Hm; unfold cunglue; simpl; rewrite Es, E0; reflexivity.
Qed.
