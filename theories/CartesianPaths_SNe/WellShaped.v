(** Well-shaped terms of C1b-SNe: a term has a shape when its
    variables, [if]s and path applications are used at the shapes of
    their types; shapes are stable under renaming and substitution of
    dimensions, and every judgment presupposes that its terms and types
    are well shaped.

    Source: Written here, for the idempotence of the normalization
    function (Decision.v), which reads a variable at the shape of its
    type. A shape is what is left of a type with its endpoints erased,
    so this is C1b-SNe's typing (Typing.v) without conversion, and its
    presupposition needs no inversion of typing.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.NormalForms, CartesianPaths_SNe.Inversion,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export NormalForms Inversion.
Import ListNotations.

(** * Well-shaped terms and types *)

Inductive wsh (D : list shape) : tm -> shape -> Prop :=
| S_var n s : nth_error D n = Some s -> wsh D (var n) s
| S_true : wsh D ttrue SBool
| S_false : wsh D tfalse SBool
| S_if C u v1 v2 :
    wshty D C -> wsh D u SBool -> wsh D v1 (shape_of C) -> wsh D v2 (shape_of C) ->
    wsh D (tif (ty_ren S C) u v1 v2) (shape_of C)
| S_plam t s : wsh D t s -> wsh D (plam t) (SPath s)
| S_papp t r s : wsh D t (SPath s) -> wsh D (papp t r) s

with wshty (D : list shape) : ty -> Prop :=
| S_bool : wshty D TBool
| S_path A a0 a1 :
    wshty D A -> wsh D a0 (shape_of A) -> wsh D a1 (shape_of A) ->
    wshty D (TPath A a0 a1).

Scheme wsh_mut := Induction for wsh Sort Prop
  with wshty_mut := Induction for wshty Sort Prop.
Combined Scheme wsh_wshty_mut from wsh_mut, wshty_mut.

(** * Stability *)

Theorem wsh_dsubst sigma D :
  (forall t s, wsh D t s -> wsh D (tm_dsubst sigma t) s) /\
  (forall A, wshty D A -> wshty D (ty_dsubst sigma A)).
Proof.
  revert sigma; enough (H : forall D,
    (forall t s, wsh D t s -> forall sigma, wsh D (tm_dsubst sigma t) s) /\
    (forall A, wshty D A -> forall sigma, wshty D (ty_dsubst sigma A)))
    by (intros sigma; split; intros; apply H; auto).
  intros D'; apply wsh_wshty_mut; intros; simpl; try now constructor.
  - rewrite ty_dsubst_ren, <- (shape_of_dsubst sigma C).
    constructor; rewrite ?shape_of_dsubst; auto.
  - constructor; rewrite ?shape_of_dsubst; auto.
Qed.

Theorem wsh_ren xi D D' :
  (forall n s, nth_error D n = Some s -> nth_error D' (xi n) = Some s) ->
  (forall t s, wsh D t s -> wsh D' (tm_ren xi t) s) /\
  (forall A, wshty D A -> wshty D' (ty_ren xi A)).
Proof.
  intros Hxi; apply wsh_wshty_mut; intros; simpl; try now constructor; auto.
  - rewrite ty_ren_up_shift, <- (shape_of_ren xi C).
    constructor; rewrite ?shape_of_ren; auto.
  - constructor; rewrite ?shape_of_ren; auto.
Qed.

Corollary wshty_shift D s A : wshty D A -> wshty (s :: D) (ty_ren S A).
Proof. apply wsh_ren; intros n s' H; exact H. Qed.

(** * Presupposition *)

Lemma map_shape_dshift Gamma : map shape_of (dshift_ctx Gamma) = map shape_of Gamma.
Proof.
  unfold dshift_ctx; rewrite map_map; apply map_ext; intros A; apply shape_of_dsubst.
Qed.

Lemma in_ctx_shape Gamma n A :
  in_ctx Gamma n A -> nth_error (map shape_of Gamma) n = Some (shape_of A).
Proof. induction 1; simpl; rewrite ?shape_of_ren; auto. Qed.

Lemma shape_of_dsubst1 r A : shape_of (ty_dsubst1 r A) = shape_of A.
Proof. apply shape_of_dsubst. Qed.

Theorem judg_wsh :
  (forall Gamma, wf_ctx Gamma ->
     forall n A, in_ctx Gamma n A -> wshty (map shape_of Gamma) A) /\
  (forall Gamma A, wf_ty Gamma A -> wshty (map shape_of Gamma) A) /\
  (forall Gamma t A, has_ty Gamma t A ->
     wsh (map shape_of Gamma) t (shape_of A) /\ wshty (map shape_of Gamma) A) /\
  (forall Gamma A B, ty_eq Gamma A B ->
     wshty (map shape_of Gamma) A /\ wshty (map shape_of Gamma) B) /\
  (forall Gamma t u A, tm_eq Gamma t u A ->
     wsh (map shape_of Gamma) t (shape_of A) /\ wsh (map shape_of Gamma) u (shape_of A) /\
     wshty (map shape_of Gamma) A).
Proof.
  apply judg_mut; intros; rewrite ?map_shape_dshift in *; rewrite ?shape_of_dsubst1 in *;
    simpl in *; intuition (try now constructor).
  all: try match goal with H : in_ctx [] _ _ |- _ => inversion H end.
  all: try match goal with H : in_ctx (_ :: _) _ _ |- _ =>
    inversion H; subst; apply wshty_shift; eauto end.
  all: try (constructor; apply in_ctx_shape; assumption).
  all: try match goal with E : ty_eq _ ?A ?B |- wsh _ _ (shape_of ?B) =>
    rewrite <- (ty_eq_shape_of _ _ _ E); assumption end.
  all: try eauto.
  (* The second side of [TE_path] and [E_if]. *)
  all: try match goal with E : ty_eq _ ?A ?A' |- wshty _ (TPath ?A' _ _) =>
    constructor; [assumption | rewrite <- (ty_eq_shape_of _ _ _ E); assumption ..] end.
  all: try match goal with E : ty_eq _ ?C ?C' |- wsh _ (tif (ty_ren S ?C') _ _ _) _ =>
    rewrite (ty_eq_shape_of _ _ _ E); constructor;
    [assumption | assumption | rewrite <- (ty_eq_shape_of _ _ _ E); assumption ..] end.
  (* Endpoints and lines of a path type. *)
  all: try match goal with H : wshty _ (TPath _ _ _) |- _ =>
    inversion H; subst; first [apply wsh_dsubst; assumption | assumption] end.
  (* [E_if_true] and [E_if_false]. *)
  all: try (constructor; [assumption | constructor | assumption | assumption]).
  (* [E_path_beta] and [E_path_eta]. *)
  all: try match goal with H : wsh _ (plam _) _ |- _ =>
    inversion H; subst; apply wsh_dsubst; assumption end.
  constructor; econstructor; apply wsh_dsubst; eassumption.
Qed.

(** * Examples *)

(** [p x], for [p] a variable of the shape of a path of booleans. *)
Example wsh_papp_example : wsh [SPath SBool] (papp (var 0) (dvar 0)) SBool.
Proof. repeat econstructor. Qed.

(** The same variable at [bool] is not well shaped. *)
Example wsh_var_example : ~ wsh [SPath SBool] (var 0) SBool.
Proof. intros H; inversion H; discriminate. Qed.
