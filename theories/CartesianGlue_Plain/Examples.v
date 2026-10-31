(** Examples of C2-Plain's judgments: the counterexample of the finding
    of 2026-10-23 on C2's plain terms, restated in the fragment. With a
    boolean [x] in the context and the dimension [i] free, the motives
    [C(w) = Glue [i = 0 ↦ (bool, (z. z, z. if w z z))] bool] and
    [C'(w)], the same with [x] for [w], agree at [w = x], so that
    [t = if_C x b b] and [u = if_C' x b b], with [b = glue [i = 0 ↦ true]
    true], have the same type. Their motives differ only in the part of
    the equivalence that does not act, which C2's readback leaves out.

    Source: Written here, after the finding of 2026-10-23 on C2's
    Dec part (d6) (git history of docs/process/backlog.md, where the
    motives carry [p : isEquiv (λz. z)] and [x : bool → bool]).

    System: CartesianGlue_Plain. Layer: specification.
    Dependencies: CartesianGlue_Plain.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianGlue_Plain Require Export Stability.
Import ListNotations.

(** * The terms *)

(** The cofibration [i = 0], with [i] the dimension variable 0. *)
Definition c_i0 : cof := ceq (dvar 0) d0.

(** A Glue type over [bool] whose equivalence is the identity, with
    [g] the inverse part, from [bool] to [bool]. *)
Definition glue_id (g : tm) : ty := TGlue c_i0 TBool (qeqv (var 0) g) TBool.

(** The motives, in the context [w : bool, x : bool]: under the binder
    of the inverse part, [w] is the variable 1 and [x] the variable 2. *)
Definition mot_w : ty := glue_id (tif TBool (var 1) (var 0) (var 0)).
Definition mot_x : ty := glue_id (tif TBool (var 2) (var 0) (var 0)).

Definition b_true : tm := glue c_i0 ttrue ttrue.

Definition t_w : tm := tif mot_w (var 0) b_true b_true.
Definition t_x : tm := tif mot_x (var 0) b_true b_true.

(** The motives differ, and agree at [w = x]. *)
Example mot_differ : mot_w <> mot_x.
Proof. discriminate. Qed.

Example mot_agree : ty_subst1 (var 0) mot_w = ty_subst1 (var 0) mot_x.
Proof. reflexivity. Qed.

(** * Their typing *)

Lemma wf_ctx_bools phi n : wf_ctx phi (repeat TBool n).
Proof.
  induction n as [| n IH]; [apply C_nil | apply C_cons; [exact IH | now apply W_bool]].
Qed.

Lemma has_ty_var_bool phi n k :
  k < n -> has_ty phi (repeat TBool n) (var k) TBool.
Proof.
  intros Hk; apply T_var; [apply wf_ctx_bools |].
  revert n Hk; induction k as [| k IH]; intros [| n] Hk; try lia;
    change TBool with (ty_ren S TBool) at 2; constructor; apply IH; lia.
Qed.

(** [if v z z] at [bool], with [z] the variable 0. *)
Lemma has_ty_if_bool phi n v :
  has_ty phi (repeat TBool (S n)) v TBool ->
  has_ty phi (repeat TBool (S n)) (tif TBool v (var 0) (var 0)) TBool.
Proof.
  intros Hv; change TBool with (ty_subst1 v TBool) at 2.
  apply T_if; [apply W_bool, (wf_ctx_bools _ (S (S n))) | exact Hv | |];
    apply has_ty_var_bool; auto with arith.
Qed.

Lemma wf_glue_id phi n g :
  has_ty (c_i0 :: phi) (repeat TBool (S n)) g TBool ->
  wf_ty phi (repeat TBool n) (glue_id g).
Proof.
  intros Hg; apply W_glue; [apply W_bool, wf_ctx_bools | apply W_bool, wf_ctx_bools
  | apply (has_ty_var_bool _ (S n)); auto with arith | exact Hg].
Qed.

(** [b] at each instance [glue_id g] of the motives. *)
Lemma has_ty_b_true phi n g :
  has_ty (c_i0 :: phi) (repeat TBool (S n)) g TBool ->
  has_ty phi (repeat TBool n) b_true (glue_id g).
Proof.
  intros Hg; apply T_glue; [now apply wf_glue_id | apply T_true, wf_ctx_bools
  | apply T_true, wf_ctx_bools | apply E_refl, T_true, wf_ctx_bools].
Qed.

Example t_w_typed : has_ty [] [TBool] t_w (ty_subst1 (var 0) mot_w).
Proof.
  apply T_if.
  - apply (wf_glue_id _ 2), has_ty_if_bool, (has_ty_var_bool _ 3); auto.
  - apply (has_ty_var_bool _ 1); auto.
  - apply (has_ty_b_true _ 1), (has_ty_if_bool _ 1), T_true, (wf_ctx_bools _ 2).
  - apply (has_ty_b_true _ 1), (has_ty_if_bool _ 1), T_false, (wf_ctx_bools _ 2).
Qed.

Example t_x_typed : has_ty [] [TBool] t_x (ty_subst1 (var 0) mot_w).
Proof.
  rewrite mot_agree; apply T_if.
  - apply (wf_glue_id _ 2), has_ty_if_bool, (has_ty_var_bool _ 3); auto.
  - apply (has_ty_var_bool _ 1); auto.
  - apply (has_ty_b_true _ 1), (has_ty_if_bool _ 1), (has_ty_var_bool _ 2); auto.
  - apply (has_ty_b_true _ 1), (has_ty_if_bool _ 1), (has_ty_var_bool _ 2); auto.
Qed.

(** * Equations at the face *)

(** Under [i = 0], the Glue type is its [T] and [b] is its part. *)
Example glue_id_face : ty_eq [c_i0] [] (glue_id (var 0)) TBool.
Proof.
  apply TE_glue_face; [apply (wf_glue_id _ 0), (has_ty_var_bool _ 1); auto
  | apply E_hyp, in_eq].
Qed.

Example b_true_face : tm_eq [c_i0] [] b_true ttrue (glue_id (var 0)).
Proof.
  apply E_glue_face; [apply (has_ty_b_true _ 0), (has_ty_var_bool _ 1); auto
  | apply E_hyp, in_eq].
Qed.
