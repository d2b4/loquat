(** A Kripke gluing relation between C1b's terms, judged under no
    cofibration hypotheses, and the values of its evaluation (Domain.v),
    toward the soundness of normalization by evaluation: a term is glued
    to a value at [bool] when, after every substitution of dimensions,
    it is judgmentally equal to the value's normal form at that stage,
    and at a path type when each of its applications, at any dimension
    term and after any substitution of dimensions, is glued to the
    value's application there. The relation is closed under
    substitution of dimensions, judgmental equality and conversion, and
    a glued term equals its value's readback (reification).

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.2
    (the gluing model, from p. 30) and §7.3.2 (Theorem 7.2,
    realizability, its reification half, p. 34), with the shape of
    OpenComputability.v's predicates, which are Kripke over
    substitutions of dimensions in the same way. Departures from the
    paper: there are no universes, so the relation is defined by
    recursion on shapes, not on a semantic type; and its Kripke
    structure is over substitutions of dimensions, as values are, and
    not over weakenings of term variables. Reflection, and glued types,
    are in GluingReflection.v.

    Why gluing: C1b-SNe gets soundness from its Tait normal forms,
    which evaluation reads back unchanged. C1b's are not: the tube of a
    stuck composition keeps each branch under its equation
    (NormalSystems.v), while evaluation reads the branch at the
    equation's unifier (Evaluation.v), where a neutral path applied to
    [0] or [1] reads as its type's endpoint. The two agree only up to
    judgmental equality at the branch's type, which is what a gluing
    relation tracks.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Reflection, CartesianPaths.Injectivity,
    CartesianPaths.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Reflection ReadingLaws.
From Loquat.CartesianPaths Require Import Injectivity.
Import ListNotations.

(** * The relation *)

Fixpoint glue (s : shape) (Gamma : list ty) (A : ty) (u : tm) (v : val) : Prop :=
  match s, A with
  | SBool, TBool =>
      has_ty [] Gamma u TBool /\
      forall rho, tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) (rnf (v rho)) TBool
  | SPath s, TPath B a0 a1 =>
      has_ty [] Gamma u (TPath B a0 a1) /\
      forall rho r,
        glue s (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)
          (fun sigma => rapp (v (dcomp sigma rho)) (dsubst sigma r))
  | _, _ => False
  end.

Lemma glue_typed s Gamma A u v : glue s Gamma A u v -> has_ty [] Gamma u A.
Proof. destruct s, A; simpl; tauto. Qed.

Lemma glue_shape s Gamma A u v : glue s Gamma A u v -> s = shape_of A.
Proof.
  revert Gamma A u v; induction s as [| s IH]; intros Gamma [| B a0 a1] u v; simpl; try easy.
  intros [Hu H]; f_equal; specialize (H dvar d0); apply IH in H.
  now rewrite H, shape_of_dsubst.
Qed.

(** Values that read alike at each stage are glued alike. *)
Lemma glue_req s Gamma A u v w :
  glue s Gamma A u v -> (forall sigma, req (v sigma) (w sigma)) -> glue s Gamma A u w.
Proof.
  revert Gamma A u v w; induction s as [| s IH]; intros Gamma [| B a0 a1] u v w;
    simpl; try easy; intros [Hu H] E; split; [exact Hu | | exact Hu |].
  - intros rho; rewrite <- (rnf_req _ _ (E rho)); apply H.
  - intros rho r; eapply IH; [apply H |]; intros sigma; apply rapp_req, E.
Qed.

(** * Substitution of dimensions *)

Theorem glue_dsubst sigma s Gamma A u v :
  vrel v v -> glue s Gamma A u v ->
  glue s (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u) (vshift sigma v).
Proof.
  intros Hv; destruct s as [| s], A as [| B a0 a1]; simpl; try easy; intros [Hu H].
  - split; [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp; apply H.
  - split; [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho r; rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_dup_dscons.
    eapply glue_req; [apply (H (dcomp rho sigma) r) |].
    intros k; apply rapp_req, Hv, seq_sym, dcomp_assoc.
Qed.

(** * Judgmental equality *)

Theorem glue_tm_eq s Gamma A u u' v :
  glue s Gamma A u v -> tm_eq [] Gamma u u' A -> has_ty [] Gamma u' A ->
  glue s Gamma A u' v.
Proof.
  revert Gamma A u u' v; induction s as [| s IH]; intros Gamma [| B a0 a1] u u' v;
    simpl; try easy; intros [_ H] Huu Hu'; split; [exact Hu' | | exact Hu' |].
  - intros rho; apply E_trans with (tm_dsubst rho u); [| apply H].
    apply E_sym; exact (tm_eq_dsubst rho _ _ _ _ Huu).
  - intros rho r; apply (IH _ _ (papp (tm_dsubst rho u) r)); [apply H | |].
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [exact (tm_eq_dsubst rho _ _ _ _ Huu) |].
      apply Entailment.E_refl.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hu').
Qed.

(** Invariance under judgmental equality of types, by inversion of
    type equality (Injectivity.v), as for OpenComputability.v's
    [ocomp_conv]. *)
Theorem glue_conv s Gamma A B u v :
  glue s Gamma A u v -> ty_eq [] Gamma A B -> glue s Gamma B u v.
Proof.
  revert Gamma A B u v; induction s as [| s IH]; intros Gamma A B u v Hu HAB;
    destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh];
    try (exfalso; exact (consistent Hc)).
  - destruct A as [| A a0 a1], B as [| B b0 b1]; simpl in *; try easy.
  - destruct A as [| A a0 a1], B as [| B b0 b1]; simpl in *; try easy.
    destruct Hh as (HA & _); destruct Hu as [Hu H]; split;
      [exact (T_conv _ _ _ _ _ Hu HAB) |].
    intros rho r; eapply IH; [apply H |].
    rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ HA).
Qed.

(** * Reification *)

(** A glued term equals its value's readback. *)
Theorem glue_reify s Gamma A u v :
  glue s Gamma A u v -> tm_eq [] Gamma u (readback s v) A.
Proof.
  revert Gamma A u v; induction s as [| s IH]; intros Gamma [| B a0 a1] u v;
    simpl; try easy; intros [Hu H].
  - specialize (H dvar); rewrite dctx_id, tm_dsubst_id in H; exact H.
  - specialize (H dshift (dvar 0)).
    rewrite ty_dsubst_dscons_shift, dctx_dshift in H.
    apply E_trans with (plam (papp (tm_dshift u) (dvar 0))).
    + exact (E_path_eta _ _ _ _ _ _ Hu).
    + apply E_plam; [now apply path_eta_typed | exact (IH _ _ _ _ H)].
Qed.
