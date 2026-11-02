(** Decision of judgmental equality in C4-SNe: two well-typed terms are
    equal exactly when their normal forms are the same term
    (Soundness.v), which C4's decider of syntax decides, and two
    well-formed types likewise.

    Source: Written here, following CartesianPaths_SNe.Decision
    (C1b-SNe), after Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Corollary 47
    (decidability of equality), p. 12.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Soundness,
    CartesianUniverses.SyntaxDec, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Soundness.
From Loquat.CartesianUniverses Require Import SyntaxDec.
Import ListNotations.

(** * Decision of equality *)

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

(** At [x], the decoding of [p x] is not [bool], for [p] a path in the
    universe from the code of [bool] to that of a path type: the
    normal form of [p x] is neutral. *)
Example El_px_not_bool : ~ ty_eq ctx_p (TEl (papp (var 0) (dvar 0))) TBool.
Proof.
  rewrite ty_eq_normty; [vm_compute; discriminate | apply El_p_wf | apply W_bool, wf_ctx_p].
Qed.

(** At [1], it is the type of paths from [true] to [false]. *)
Example El_p1_path : ty_eq ctx_p (TEl (papp (var 0) d1)) (TPath TBool ttrue tfalse).
Proof.
  apply ty_eq_normty; [apply El_p_wf | | vm_compute; reflexivity].
  apply W_path; [apply W_bool, wf_ctx_dshift, wf_ctx_p | apply T_true, wf_ctx_p
    | apply T_false, wf_ctx_p].
Qed.
