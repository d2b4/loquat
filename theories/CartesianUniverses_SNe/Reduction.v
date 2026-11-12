(** The reduction of C4-SNe: a typed weak-head reduction of terms,
    with examples.

    Source: Written here, following CartesianPaths_SNe.Reduction
    (C1b-SNe), which follows Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §2 (pp. 2–4), whose typed and deterministic
    weak-head reduction [Γ ⊢ u ≻ v : A] it restricts to C1b-SNe's
    formers. The rules are C1b-SNe's, over C4-SNe's judgments.

    [red Gamma t t' A] is the paper's [Γ ⊢ t ≻ t' : A]. It has the
    paper's conversion rule, and β-reduction and congruence for [if]
    (the paper's [natrec]) and for path application. Departures:
    - As in C1b-SNe, [if] is non-dependent, so its congruence rule gives
      the type [C] of both branches, and head rules for [if] take the
      premises of [T_if].
    - As in C1b-SNe, path types are dependent over their dimension, so
      path β and congruence of path application give the line's type
      at [r], [A[r/i]], where the paper's [Path A u v] gives [A] (p. 3).
    - The rule for path β takes the typing of the path abstraction and
      of its body, as C4-SNe's [E_path_beta] does.
    - Codes are values, and types do not reduce: [TEl] of a code is
      equal to the type it codes by [TE_El_bool] and [TE_El_path], not
      by a step, as in C4 (CartesianUniverses.Reduction).

    System: CartesianUniverses_SNe. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Examples.
Import ListNotations.

(** * The relation *)

Inductive red (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| R_conv t t' A B :
    red Gamma t t' A -> ty_eq Gamma A B -> red Gamma t t' B
(* Booleans *)
| R_if_true C v1 v2 :
    wf_ty Gamma C -> has_ty Gamma ttrue TBool ->
    has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    red Gamma (tif (ty_ren S C) ttrue v1 v2) v1 C
| R_if_false C v1 v2 :
    wf_ty Gamma C -> has_ty Gamma tfalse TBool ->
    has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    red Gamma (tif (ty_ren S C) tfalse v1 v2) v2 C
| R_if C u u' v1 v2 :
    wf_ty Gamma C -> has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    red Gamma u u' TBool ->
    red Gamma (tif (ty_ren S C) u v1 v2) (tif (ty_ren S C) u' v1 v2) C
(* Paths *)
| R_path_beta A a0 a1 t r :
    has_ty Gamma (plam t) (TPath A a0 a1) ->
    has_ty (dshift_ctx Gamma) t A ->
    red Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A)
| R_papp A a0 a1 t t' r :
    red Gamma t t' (TPath A a0 a1) ->
    red Gamma (papp t r) (papp t' r) (ty_dsubst1 r A).

(** Sequences of steps, each at the type of the first term. *)
Inductive reds (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| reds_refl t A : has_ty Gamma t A -> reds Gamma t t A
| reds_step t u v A :
    red Gamma t u A -> reds Gamma u v A -> reds Gamma t v A.

(** * Examples *)

(** [if true then bool else (true = false) ≻ bool], between codes. *)
Example red_if_codes :
  red [] (tif (ty_ren S (TU 0)) ttrue (cbool 0) cpath_tf) (cbool 0) (TU 0).
Proof.
  apply R_if_true; [apply W_U | apply T_true | apply T_cbool | apply cpath_tf_typed];
    apply C_nil.
Qed.

(** [if false then true else false ≻ false], at the decoding of
    [bool]'s code. *)
Example red_if_El :
  red [] (tif (ty_ren S TBool) tfalse ttrue tfalse) tfalse (TEl (cbool 0)).
Proof.
  apply R_conv with TBool; [| apply TE_sym, TE_El_bool, C_nil].
  apply R_if_false; [apply W_bool | apply T_false | apply T_true | apply T_false];
    apply C_nil.
Qed.

(** The constant path at [bool]'s code in the universe. *)
Lemma refl_cbool_typed :
  has_ty [] (plam (cbool 0)) (TPath (TU 0) (cbool 0) (cbool 0)).
Proof.
  apply T_plam; cbn.
  - apply T_cbool, C_nil.
  - apply E_refl, T_cbool, C_nil.
  - apply E_refl, T_cbool, C_nil.
Qed.

(** [(Λx.bool) 1 ≻ bool], a path β step in the universe. *)
Example red_cbool_beta : red [] (papp (plam (cbool 0)) d1) (cbool 0) (TU 0).
Proof.
  exact (R_path_beta [] (TU 0) (cbool 0) (cbool 0) (cbool 0) d1 refl_cbool_typed
    (T_cbool _ C_nil)).
Qed.

(** Two steps from [if true then (Λx.bool) 0 else bool] to [bool]. *)
Example reds_if_beta :
  reds [] (tif (ty_ren S (TU 0)) ttrue (papp (plam (cbool 0)) d0) (cbool 0))
    (cbool 0) (TU 0).
Proof.
  assert (Hp : has_ty [] (papp (plam (cbool 0)) d0) (TU 0))
    by exact (T_papp [] (TU 0) (cbool 0) (cbool 0) (plam (cbool 0)) d0
                refl_cbool_typed).
  apply reds_step with (papp (plam (cbool 0)) d0).
  - apply R_if_true; [apply W_U, C_nil | apply T_true, C_nil | exact Hp
      | apply T_cbool, C_nil].
  - apply reds_step with (cbool 0);
      [exact (R_path_beta [] (TU 0) (cbool 0) (cbool 0) (cbool 0) d0
                refl_cbool_typed (T_cbool _ C_nil)) |].
    apply reds_refl, T_cbool, C_nil.
Qed.
