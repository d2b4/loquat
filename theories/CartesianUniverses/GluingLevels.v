(** The levels of C4's gluing family (Gluing.v) are extensional, so its
    derivations and the relations [gl] and [gty] hold along equal closures
    and computations, after substitutions of dimensions and at higher
    levels. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbePerExt.v and NbePerLevels.v,
    with the laws of GluingExt.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingFamilyMove, CartesianUniverses.NbeRegular,
    CartesianUniverses.ReadingLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.DimStability, CartesianUniverses.NbeCtx,
    CartesianInterval.Stages, CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Stages Syntax.
From Loquat.CartesianUniverses Require Export GluingFamilyMove.
From Loquat.CartesianUniverses Require Import NbeRegular ReadingLaws SyntaxLaws
  DimStability NbeCtx.
Import ListNotations.

(** * The levels are extensional *)

Lemma gels_ext l : forall j A rho rho' delta delta' Gamma T,
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gels l j A rho delta Gamma T -> gels l j A rho' delta' Gamma T.
Proof.
  induction l as [|l IH]; intros j A rho rho' delta delta' Gamma T Gr Gr' Er Ed; cbn; [intros [] |].
  destruct (Nat.eqb j l).
  - intros (P & E & D & H); exists P, E; split; [| exact H].
    exact (glu_move l (gels l) (fun k _ => IH k) _ _ _ _ _ D Gr _ _ Gr' Er Ed).
  - apply IH; assumption.
Qed.

Theorem glu_ext l A rho rho' delta delta' P E :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  glu l A rho delta P E -> glu l A rho' delta' P E.
Proof.
  intros Gr Gr' Er Ed D.
  exact (glu_move l (gels l) (fun k _ => gels_ext l k) _ _ _ _ _ D Gr _ _ Gr' Er Ed).
Qed.

(** Two derivations at the same closure give the same relations. *)
Theorem glu_irrel l A rho delta P E P' E' :
  glu l A rho delta P E -> glu l A rho delta P' E' -> cereg rho ->
  gty_same P P' /\ gtm_same E E'.
Proof.
  intros D D' Gr.
  exact (proj2 (glu_laws l (gels l) (fun k _ => gels_ext l k) _ _ _ _ _ D Gr) _ _ _ _ Gr
    (ceenv_refl _) (seq_refl _) D').
Qed.

(** A derivation's term relation along equal computations. *)
Lemma glu_tm_comp l A rho delta P E Gamma T u c c' : glu l A rho delta P E -> cereg rho ->
  creg c' -> comp_eq c c' -> E Gamma T u c -> E Gamma T u c'.
Proof. intros D Gr; exact (glu_tm_eq _ (gels _) (fun k _ => gels_ext _ k) _ _ _ _ _ _ _ _ _ _ D Gr). Qed.

(** * [gl] and [gty] along equal closures *)

Theorem gl_ext l A rho rho' delta delta' Gamma T u c c' :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' -> creg c' -> comp_eq c c' ->
  gl l A rho delta Gamma T u c -> gl l A rho' delta' Gamma T u c'.
Proof.
  intros Gr Gr' Er Ed Gc Ec H sigma; destruct (H sigma) as (P & E & D & He); exists P, E.
  assert (D' := glu_ext _ _ _ _ _ _ _ _ (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')
    (ceenv_shift _ _ _ Er) (dcomp_seq _ _ _ _ (seq_refl _) Ed) D).
  split; [exact D' |].
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D' (cereg_shift sigma _ Gr') (creg_shift _ _ Gc)
    (comp_eq_shift _ _ _ Ec) He).
Qed.

(** A term's [gl], at the identity stage. *)
Lemma gl_id l A rho delta Gamma T u c : cereg rho -> creg c -> gl l A rho delta Gamma T u c ->
  exists P E, glu l A rho delta P E /\ E Gamma T u c.
Proof.
  intros Gr Rc H; destruct (H dvar) as (P & E & D & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D) as D1.
  exists P, E; split; [exact D1 |].
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gr Rc (comp_eq_shift_dvar _ Rc) He).
Qed.

Theorem gty_ext l A rho rho' delta delta' Gamma T :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gty l A rho delta Gamma T -> gty l A rho' delta' Gamma T.
Proof.
  intros Gr Gr' Er Ed H sigma; destruct (H sigma) as (P & E & D & He); exists P, E; split; [| exact He].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')
    (ceenv_shift _ _ _ Er) (dcomp_seq _ _ _ _ (seq_refl _) Ed) D).
Qed.

(** * [gl] and [gty] after a substitution of dimensions *)

Theorem gl_dsubst l tau A rho delta Gamma T u c : cereg rho -> creg c ->
  gl l A rho delta Gamma T u c ->
  gl l A (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma) (ty_dsubst tau T) (tm_dsubst tau u)
    (comp_shift tau c).
Proof.
  intros Gr Gc H sigma; destruct (H (dcomp sigma tau)) as (P & E & D & He); exists P, E.
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp in *.
  assert (D' := glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift sigma _ (cereg_shift tau _ Gr))
    (ceenv_sym _ _ (ceenv_shift_comp sigma tau _ Gr)) (dcomp_assoc _ _ _) D).
  split; [exact D' |].
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D' (cereg_shift sigma _ (cereg_shift tau _ Gr))
    (creg_shift _ _ (creg_shift _ _ Gc)) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Gc)) He).
Qed.

Theorem gty_dsubst l tau A rho delta Gamma T : cereg rho ->
  gty l A rho delta Gamma T ->
  gty l A (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma) (ty_dsubst tau T).
Proof.
  intros Gr H sigma; destruct (H (dcomp sigma tau)) as (P & E & D & He); exists P, E.
  rewrite dctx_comp, ty_dsubst_comp in *.
  split; [| exact He].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift sigma _ (cereg_shift tau _ Gr))
    (ceenv_sym _ _ (ceenv_shift_comp sigma tau _ Gr)) (dcomp_assoc _ _ _) D).
Qed.

(** * Cumulativity *)

(** A derivation holds at a higher level, with relations at the universes
    equal to the given ones below the given level, keeping its relations. *)
Lemma glu_lift l l' G G' A rho delta P E : l <= l' ->
  (forall j, j < l -> forall A rho delta Gamma T, G j A rho delta Gamma T <-> G' j A rho delta Gamma T) ->
  glu_ l G A rho delta P E -> glu_ l' G' A rho delta P E.
Proof.
  intros Hl HG; induction 1;
    try solve [ econstructor; eauto ].
  apply glu_univ; [lia | assumption |].
  refine (gtm_same_by _ _ _ _ H1 (gtm_same_refl _) _); intros Gamma T u c; unfold guniv_tm.
  split; intros (Hb & Hr & Hc & Hn); (split; [exact Hb | split; [exact Hr | split; [| exact Hn]]]);
    intros A' delta' Hd; [apply HG; [exact H | exact (Hc _ _ Hd)] | apply (HG j H); exact (Hc _ _ Hd)].
Qed.

(** At a level above [j], [gels] holds what a derivation at level [j] gives. *)
Lemma gels_lt l j : j < l -> forall A rho delta Gamma T,
  gels l j A rho delta Gamma T <-> exists P E, glu j A rho delta P E /\ P Gamma T.
Proof.
  induction l as [|l IH]; intros Hj A rho delta Gamma T; [lia |]; cbn.
  destruct (Nat.eqb_spec j l) as [-> | Hne]; [reflexivity |].
  apply IH; lia.
Qed.

Lemma gels_cumu l l' j : j < l -> l <= l' -> forall A rho delta Gamma T,
  gels l j A rho delta Gamma T <-> gels l' j A rho delta Gamma T.
Proof.
  intros Hj Hl A rho delta Gamma T; rewrite (gels_lt l j Hj), (gels_lt l' j ltac:(lia)); reflexivity.
Qed.

Theorem glu_cumu l l' A rho delta P E : l <= l' -> glu l A rho delta P E -> glu l' A rho delta P E.
Proof.
  intros Hl; apply glu_lift; [exact Hl |].
  intros j Hj; exact (gels_cumu l l' j Hj Hl).
Qed.

Theorem gl_cumu l l' A rho delta Gamma T u c : l <= l' ->
  gl l A rho delta Gamma T u c -> gl l' A rho delta Gamma T u c.
Proof.
  intros Hl H sigma; destruct (H sigma) as (P & E & D & He); exists P, E; split; [| exact He].
  exact (glu_cumu _ _ _ _ _ _ _ Hl D).
Qed.

Theorem gty_cumu l l' A rho delta Gamma T : l <= l' ->
  gty l A rho delta Gamma T -> gty l' A rho delta Gamma T.
Proof.
  intros Hl H sigma; destruct (H sigma) as (P & E & D & He); exists P, E; split; [| exact He].
  exact (glu_cumu _ _ _ _ _ _ _ Hl D).
Qed.

(** * Examples *)

(** [true] stays glued after a substitution of dimensions, and at a higher level. *)
Example gl_true_dsubst l tau :
  gl (S l) TBool (cenv_shift tau (fun _ _ _ => RBot)) (dcomp tau dvar) [] TBool ttrue
    (comp_shift tau (fun _ _ => RNf ttrue)).
Proof.
  apply (gl_cumu l); [lia |].
  apply (gl_dsubst l tau TBool _ dvar [] TBool ttrue); [| | exact (gl_true l)].
  - intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
