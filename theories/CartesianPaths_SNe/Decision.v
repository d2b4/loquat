(** Decision of judgmental equality in C1b-SNe: a well-typed term is
    judgmentally equal to its normal form, as computed by the
    normalization function, and so is a well-formed type; two
    well-typed terms are equal exactly when their normal forms are the
    same term, which is decidable.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Theorem 42
    (correctness of normalization) and Corollary 47 (decidability of
    equality), p. 12; and Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, Theorem
    7.5 (soundness, p. 36).
    Departure: soundness comes from C1b-SNe's Tait normalization
    (Normalization.v) through completeness and idempotence, not from a
    gluing model.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Idempotence,
    CartesianPaths_SNe.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianPaths_SNe Require Export Idempotence Normalization.
Import ListNotations.

(** * Soundness *)

Theorem norm_sound Gamma t A : has_ty Gamma t A -> tm_eq Gamma t (norm Gamma A t) A.
Proof.
  intros H; destruct (normalization _ _ _ H) as (v & Hv & Htv).
  rewrite (completeness _ _ _ _ Htv), norm_nf; auto.
  apply (proj2 (proj2 (proj2 (proj2 judg_wsh))) _ _ _ _ Htv).
Qed.

Theorem normty_sound Gamma A : wf_ty Gamma A -> ty_eq Gamma A (normty Gamma A).
Proof.
  intros H; destruct (normalization_ty _ _ H) as (N & HN & HAN).
  rewrite (completeness_ty _ _ _ HAN), normty_nf; auto.
  apply (proj1 (proj2 (proj2 (proj2 judg_wsh))) _ _ _ HAN).
Qed.

(** * Equality of syntax *)

Definition dim_dec (r s : dim) : {r = s} + {r <> s}.
Proof. decide equality; apply Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

Definition cof_dec (a b : cof) : {a = b} + {a <> b}.
Proof. decide equality; apply dim_dec. Defined. (* computes: a decider, run by reduction *)

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality.
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)

(** * Decision of equality *)

Theorem tm_eq_norm Gamma t u A :
  has_ty Gamma t A -> has_ty Gamma u A ->
  tm_eq Gamma t u A <-> norm Gamma A t = norm Gamma A u.
Proof.
  intros Ht Hu; split; [apply completeness |]; intros E.
  eapply E_trans; [apply norm_sound, Ht |]; rewrite E; apply E_sym, norm_sound, Hu.
Qed.

Theorem ty_eq_normty Gamma A B :
  wf_ty Gamma A -> wf_ty Gamma B ->
  ty_eq Gamma A B <-> normty Gamma A = normty Gamma B.
Proof.
  intros HA HB; split; [apply completeness_ty |]; intros E.
  eapply TE_trans; [apply normty_sound, HA |]; rewrite E; apply TE_sym, normty_sound, HB.
Qed.

Theorem tm_eq_dec Gamma t u A :
  has_ty Gamma t A -> has_ty Gamma u A -> {tm_eq Gamma t u A} + {~ tm_eq Gamma t u A}.
Proof.
  intros Ht Hu; destruct (tm_dec (norm Gamma A t) (norm Gamma A u)) as [E | E];
    [left | right]; rewrite (tm_eq_norm _ _ _ _ Ht Hu); exact E.
Defined. (* computes: a decider, run by reduction *)

Theorem ty_eq_dec Gamma A B :
  wf_ty Gamma A -> wf_ty Gamma B -> {ty_eq Gamma A B} + {~ ty_eq Gamma A B}.
Proof.
  intros HA HB; destruct (ty_dec (normty Gamma A) (normty Gamma B)) as [E | E];
    [left | right]; rewrite (ty_eq_normty _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** At [x], the variable [p : Path bool true false] is not [true]:
    their normal forms differ. *)
Example papp_not_true : ~ tm_eq ctx_p (papp (var 0) (dvar 0)) ttrue TBool.
Proof.
  rewrite tm_eq_norm; [discriminate | exact papp_var_typed | apply T_true, wf_ctx_p].
Qed.

(** [if p 0 then false else true] is [false], since [p] is [true] at
    [0]: the decision reads the boundary of a variable from its type. *)
Example if_p0 :
  tm_eq ctx_p (tif (ty_ren S TBool) (papp (var 0) d0) tfalse ttrue) tfalse TBool.
Proof.
  apply tm_eq_norm; [| apply T_false, wf_ctx_p | reflexivity].
  apply T_if; [apply W_bool, wf_ctx_p | exact (T_papp _ _ _ _ _ d0 p_typed)
    | apply T_false, wf_ctx_p | apply T_true, wf_ctx_p].
Qed.
