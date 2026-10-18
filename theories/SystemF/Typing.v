(** Typing and call-by-value reduction for Church-style System F.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, figure 23-1, with de Bruijn type variables: the
    context lists only the types of term variables, and is shifted when
    a type abstraction binds a new type variable, as in the de Bruijn
    solutions to the POPLmark challenge (Aydemir et al., TPHOLs 2005).
    Types need no well-formedness judgment, since their free variables
    stand for any type.

    System: SystemF. Layer: specification.
    Dependencies: SystemF.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemF Require Import Syntax.
Import ListNotations.

(** * Typing *)

(** A context lists the types of the free term variables; index [x] has
    type [nth_error G x]. *)
Definition ctx := list ty.

(** Shift the free type variables of every type in a context. *)
Definition shift_ctx (G : ctx) : ctx := map (ren_ty S) G.

Inductive has_type (G : ctx) : tm -> ty -> Prop :=
| T_var x A :
    nth_error G x = Some A ->
    has_type G (var x) A
| T_lam A B t :
    has_type (A :: G) t B ->
    has_type G (lam A t) (TArr A B)
| T_app A B t u :
    has_type G t (TArr A B) ->
    has_type G u A ->
    has_type G (app t u) B
| T_tlam A t :
    has_type (shift_ctx G) t A ->
    has_type G (tlam t) (TAll A)
| T_tapp A B t :
    has_type G t (TAll A) ->
    has_type G (tapp t B) (subst1_ty B A).

(** The polymorphic identity and its type. *)
Definition id_ty : ty := TAll (TArr (TVar 0) (TVar 0)).
Definition poly_id : tm := tlam (lam (TVar 0) (var 0)).

Example poly_id_typed : has_type [] poly_id id_ty.
Proof. repeat econstructor. Qed.

(** The identity applied to itself, at its own type. *)
Example self_app_typed :
  has_type [] (app (tapp poly_id id_ty) poly_id) id_ty.
Proof.
  eapply T_app; [| apply poly_id_typed].
  apply (T_tapp _ (TArr (TVar 0) (TVar 0))), poly_id_typed.
Qed.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_tlam t : value (tlam t).

Inductive step : tm -> tm -> Prop :=
| S_beta A t v :
    value v ->
    step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' ->
    step (app t u) (app t' u)
| S_app2 v u u' :
    value v ->
    step u u' ->
    step (app v u) (app v u')
| S_tbeta t B :
    step (tapp (tlam t) B) (subst1_tm_ty B t)
| S_tapp t t' B :
    step t t' ->
    step (tapp t B) (tapp t' B).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

Example self_app_steps :
  steps (app (tapp poly_id id_ty) poly_id) poly_id.
Proof.
  econstructor 2; [apply S_app1, S_tbeta | cbn].
  econstructor 2; [apply S_beta; constructor | constructor].
Qed.
