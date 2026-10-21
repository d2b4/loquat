(** Reflection for C1b's gluing relation (Gluing.v): a well-typed term
    is glued, at a glued type, to its own reflection as a value, and a
    glued type equals its semantic type's readback. The relation is
    first read at one stage ([rglue]), which is invariant under
    judgmental equality of terms and of types: [glue] holds when the term is
    typed and [rglue] holds at every stage, and conversely for values
    that read pointwise equal stages alike. A type is glued to a
    semantic type when, at every stage, the semantic type has the type's
    shape, its lines are glued types and its endpoints are glued to the
    type's endpoints. Reflection then goes stage by stage: a reflected
    path reads, at [0] and [1], as its type's endpoints, which the
    term's applications there equal judgmentally; the reflected term
    need only equal a typed one, as the readback of an [if] stuck on a
    neutral does (GluingIf.v). Types are read back by
    their lines, under the dimension they bind, and by their endpoints,
    through Gluing.v's reification of terms.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023,
    §7.3.2 (Theorem 7.2, realizability, its first two items, p. 34).
    Departures from the paper: its gluing of types relates a type to
    the readback of a semantic type, while here a glued type carries
    gluings of its endpoints, which reflection needs at [0] and [1];
    and the paper reflects a neutral value whose readback the term
    equals, while here every well-typed term is reflected as itself,
    as Domain.v's [rreflect] embeds it.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Gluing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing.
Import ListNotations.

(** * The relation at one stage *)

Fixpoint rglue (s : shape) (Gamma : list ty) (A : ty) (u : tm) (a : rd) : Prop :=
  match s, A with
  | SBool, TBool => has_ty [] Gamma u TBool /\ tm_eq [] Gamma u (rnf a) TBool
  | SPath s, TPath B a0 a1 =>
      has_ty [] Gamma u (TPath B a0 a1) /\
      forall r, rglue s Gamma (ty_dsubst1 r B) (papp u r) (rapp a r)
  | _, _ => False
  end.

Theorem rglue_tm_eq s Gamma A u u' a :
  rglue s Gamma A u a -> tm_eq [] Gamma u u' A -> has_ty [] Gamma u' A ->
  rglue s Gamma A u' a.
Proof.
  revert Gamma A u u' a; induction s as [| s IH]; intros Gamma [| B a0 a1] u u' a;
    simpl; try easy; intros [_ H] Huu Hu'; split; [exact Hu' | | exact Hu' |].
  - apply E_trans with u; [apply E_sym, Huu | exact H].
  - intros r; apply (IH _ _ (papp u r)); [apply H | |].
    + eapply E_papp; [exact Huu | apply Entailment.E_refl].
    + eapply T_papp; exact Hu'.
Qed.

(** Invariance under judgmental equality of types, as Gluing.v's
    [glue_conv]. *)
Theorem rglue_conv s Gamma A B u a :
  rglue s Gamma A u a -> ty_eq [] Gamma A B -> rglue s Gamma B u a.
Proof.
  revert Gamma A B u a; induction s as [| s IH]; intros Gamma A B u a Hu HAB;
    destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh];
    try (exfalso; exact (consistent Hc)).
  - destruct A as [| A a0 a1], B as [| B b0 b1]; simpl in *; try easy.
  - destruct A as [| A a0 a1], B as [| B b0 b1]; simpl in *; try easy.
    destruct Hh as (HA & _); destruct Hu as [Hu H]; split;
      [exact (T_conv _ _ _ _ _ Hu HAB) |].
    intros r; eapply IH; [apply H | exact (ty_eq_dsubst1 _ _ _ _ r HA)].
Qed.

(** [glue] from [rglue] at every stage. *)
Theorem glue_of_rglue s Gamma A u v :
  has_ty [] Gamma u A ->
  (forall tau, rglue s (dctx tau Gamma) (ty_dsubst tau A) (tm_dsubst tau u) (v tau)) ->
  glue s Gamma A u v.
Proof.
  revert Gamma A u v; induction s as [| s IH]; intros Gamma [| B a0 a1] u v Hu H;
    simpl; try (specialize (H dvar); simpl in H; easy); split; try exact Hu.
  - intros rho; apply (H rho).
  - intros rho r; apply IH.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hu).
    + intros sigma; rewrite dctx_comp, ty_dsubst_dscons_comp, <- ty_dsubst1_dup.
      cbn [tm_dsubst]; rewrite tm_dsubst_comp.
      exact (proj2 (H (dcomp sigma rho)) (dsubst sigma r)).
Qed.

(** [rglue] at every stage from [glue], for a value that reads
    pointwise equal stages alike. *)
Lemma rglue_req s Gamma A u a b : rglue s Gamma A u a -> req a b -> rglue s Gamma A u b.
Proof.
  revert Gamma A u a b; induction s as [| s IH]; intros Gamma [| B a0 a1] u a b;
    simpl; try easy; intros [Hu H] E; split; try exact Hu.
  - now rewrite <- (rnf_req _ _ E).
  - intros r; eapply IH; [apply H | apply rapp_req, E].
Qed.

Theorem rglue_of_glue s Gamma A u v :
  vrel v v -> glue s Gamma A u v ->
  forall tau, rglue s (dctx tau Gamma) (ty_dsubst tau A) (tm_dsubst tau u) (v tau).
Proof.
  revert Gamma A u v; induction s as [| s IH]; intros Gamma [| B a0 a1] u v Hv;
    simpl; try easy; intros [Hu H] tau; split.
  - exact (has_ty_dsubst tau _ _ _ Hu).
  - apply H.
  - exact (has_ty_dsubst tau _ _ _ Hu).
  - intros r.
    assert (Hw : vrel (fun sigma => rapp (v (dcomp sigma tau)) (dsubst sigma r))
                      (fun sigma => rapp (v (dcomp sigma tau)) (dsubst sigma r))).
    { intros sigma sigma' e; rewrite (dsubst_seq _ _ r e).
      apply rapp_req, Hv, dcomp_seq; [exact e | intros n; reflexivity]. }
    pose proof (IH _ _ _ _ Hw (H tau r) dvar) as G.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G.
    rewrite ty_dsubst1_dup; eapply rglue_req; [exact G |].
    rewrite dsubst_id; apply rapp_req, Hv, dcomp_id_l.
Qed.

(** * Glued types *)

(** A type glued to a semantic type at one stage. *)
Fixpoint rglue_ty (s : shape) (Gamma : list ty) (A : ty) (T : rty) : Prop :=
  match s, A, T with
  | SBool, TBool, RTBool => True
  | SPath s, TPath B a0 a1, RTPath L e0 e1 =>
      (forall r, rglue_ty s Gamma (ty_dsubst1 r B) (L r)) /\
      rglue s Gamma (ty_dsubst1 d0 B) a0 e0 /\
      rglue s Gamma (ty_dsubst1 d1 B) a1 e1
  | _, _, _ => False
  end.

(** A type glued to a semantic type at every stage. *)
Definition glue_ty (s : shape) (Gamma : list ty) (A : ty) (T : tval) : Prop :=
  wf_ty [] Gamma A /\
  forall tau, rglue_ty s (dctx tau Gamma) (ty_dsubst tau A) (T tau).

Lemma glue_ty_dsubst sigma s Gamma A T :
  glue_ty s Gamma A T -> glue_ty s (dctx sigma Gamma) (ty_dsubst sigma A) (tshift sigma T).
Proof.
  intros [HA HT]; split; [exact (wf_ty_dsubst sigma _ _ HA) |]; intros tau.
  rewrite dctx_comp, ty_dsubst_comp; exact (HT (dcomp tau sigma)).
Qed.

(** * Reflection *)

(** At one stage, for a term judgmentally equal to a typed one, which
    need not be typed itself. *)
Theorem rglue_reflect_eq s Gamma A T e e' :
  rglue_ty s Gamma A T -> has_ty [] Gamma e A -> tm_eq [] Gamma e e' A ->
  rglue s Gamma A e (rreflect T e').
Proof.
  revert Gamma A T e e'; induction s as [| s IH]; intros Gamma [| B a0 a1] [| L e0 e1] e e';
    simpl; try easy; intros HT He Hee; split; [exact He |].
  destruct HT as (HL & H0 & H1); intros [| | j]; simpl.
  - eapply rglue_tm_eq; [exact H0 | apply E_sym; eapply E_papp0; exact He |].
    eapply T_papp; exact He.
  - eapply rglue_tm_eq; [exact H1 | apply E_sym; eapply E_papp1; exact He |].
    eapply T_papp; exact He.
  - apply IH; [apply HL | eapply T_papp; exact He |].
    eapply E_papp; [exact Hee | apply Entailment.E_refl].
Qed.

Corollary rglue_reflect s Gamma A T e :
  rglue_ty s Gamma A T -> has_ty [] Gamma e A -> rglue s Gamma A e (rreflect T e).
Proof. intros HT He; apply rglue_reflect_eq; [exact HT | exact He | apply E_refl, He]. Qed.

(** A well-typed term is glued, at a glued type, to its reflection at
    each stage. *)
Theorem glue_reflect s Gamma A T e :
  glue_ty s Gamma A T -> has_ty [] Gamma e A ->
  glue s Gamma A e (fun sigma => rreflect (T sigma) (tm_dsubst sigma e)).
Proof.
  intros [_ HT] He; apply glue_of_rglue; [exact He |].
  intros tau; apply rglue_reflect; [apply HT | exact (has_ty_dsubst tau _ _ _ He)].
Qed.

(** * Reification of types *)

(** The endpoints of a glued path type are glued to its endpoints. *)
Lemma glue_ty_end0 s Gamma B a0 a1 T :
  glue_ty (SPath s) Gamma (TPath B a0 a1) T ->
  glue s Gamma (ty_dsubst1 d0 B) a0 (fun sigma => rend0 (T sigma)).
Proof.
  intros [HA HT]; apply glue_of_rglue; [apply (wf_path_inv _ _ _ _ _ HA) |].
  intros tau; specialize (HT tau); simpl in HT; destruct (T tau) as [| L e0 e1];
    [easy |]; rewrite ty_dsubst_dsubst1; apply HT.
Qed.

Lemma glue_ty_end1 s Gamma B a0 a1 T :
  glue_ty (SPath s) Gamma (TPath B a0 a1) T ->
  glue s Gamma (ty_dsubst1 d1 B) a1 (fun sigma => rend1 (T sigma)).
Proof.
  intros [HA HT]; apply glue_of_rglue; [apply (wf_path_inv _ _ _ _ _ HA) |].
  intros tau; specialize (HT tau); simpl in HT; destruct (T tau) as [| L e0 e1];
    [easy |]; rewrite ty_dsubst_dsubst1; apply HT.
Qed.

(** The line of a glued path type, under the dimension it binds, is
    glued to the semantic type's line there. *)
Lemma glue_ty_line s Gamma B a0 a1 T :
  glue_ty (SPath s) Gamma (TPath B a0 a1) T ->
  glue_ty s (dshift_ctx Gamma) B
    (fun sigma => rline (T (dcomp sigma dshift)) (sigma 0)).
Proof.
  intros [HA HT]; split; [apply (wf_path_inv _ _ _ _ _ HA) |].
  intros tau; specialize (HT (dcomp tau dshift)); simpl in HT.
  destruct (T (dcomp tau dshift)) as [| L e0 e1]; [easy |]; simpl.
  destruct HT as [HL _]; specialize (HL (tau 0)).
  rewrite ty_dsubst1_dup in HL; rewrite <- dctx_dshift, dctx_comp.
  replace (ty_dsubst tau B) with (ty_dsubst (dscons (tau 0) (dcomp tau dshift)) B);
    [exact HL |].
  apply ty_dsubst_ext; now intros [|n].
Qed.

(** A glued type equals its semantic type's readback (Theorem 7.2's
    first half). *)
Theorem glue_ty_reify s Gamma A T :
  glue_ty s Gamma A T -> ty_eq [] Gamma A (readback_ty s T).
Proof.
  revert Gamma A T; induction s as [| s IH]; intros Gamma A T HT.
  - destruct HT as [HA HT]; specialize (HT dvar).
    destruct A; simpl in *; [now apply TE_refl | easy].
  - destruct A as [| B a0 a1]; [destruct HT as [_ HT]; specialize (HT dvar); easy |].
    simpl; apply TE_path.
    + exact (IH _ _ _ (glue_ty_line _ _ _ _ _ _ HT)).
    + exact (glue_reify _ _ _ _ _ (glue_ty_end0 _ _ _ _ _ _ HT)).
    + exact (glue_reify _ _ _ _ _ (glue_ty_end1 _ _ _ _ _ _ HT)).
Qed.
