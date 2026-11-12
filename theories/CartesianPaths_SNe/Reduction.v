(** The reduction of C1b-SNe: a typed weak-head reduction of terms,
    with examples.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–4), whose typed and
    deterministic weak-head reduction [Γ ⊢ u ≻ v : A] is restricted to
    C1b-SNe's formers, as CartesianPaths.Reduction (C1b) restricts it to
    C1b's.

    [red Gamma t t' A] is the paper's [Γ ⊢ t ≻ t' : A]. It has the
    paper's conversion rule, and β-reduction and congruence for [if]
    (the paper's [natrec]) and for path application. Departures:
    - [if] is non-dependent, so its congruence rule gives the type [C]
      of both branches, where the paper's [natrec] gives [C[u'/x]].
    - Head rules for [if] take the premises of [T_if], and the rule for
      path β takes the typing of the path abstraction, as C1b's
      [E_path_beta] does; the paper lists the typing of the parts.
    - Path types are dependent over their dimension, as C1b-SNe's typing
      has them, so the rules for path β and for congruence of path
      application give the line's type at [r], [A[r/i]], where the
      paper's [Path A u v], whose [A] does not depend on the
      dimension, gives [A] (p. 3).
    - C1b-SNe has no reduction of types: [bool] and path types are its
      only types, and both are introductions.

    System: CartesianPaths_SNe. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Typing.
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

(** [if true then false else true ≻ false]. *)
Example red_if_true :
  red [] (tif (ty_ren S TBool) ttrue tfalse ttrue) tfalse TBool.
Proof.
  apply R_if_true; [apply W_bool | apply T_true | apply T_false | apply T_true];
    apply C_nil.
Qed.

(** [(Λx.true) 1 ≻ true]. *)
Example red_refl_true_beta : red [] (papp refl_true d1) ttrue TBool.
Proof. exact (R_path_beta [] TBool ttrue ttrue ttrue d1 refl_true_typed). Qed.

(** [(if true then Λx.true else Λx.true) 0 ≻ (Λx.true) 0], a step under
    a path application. *)
Example red_papp_if :
  red [] (papp (tif (ty_ren S (TPath TBool ttrue ttrue)) ttrue refl_true refl_true) d0)
    (papp refl_true d0) TBool.
Proof.
  apply (R_papp [] TBool ttrue ttrue).
  apply R_if_true; [apply wf_ty_example | apply T_true, C_nil
    | apply refl_true_typed | apply refl_true_typed].
Qed.

(** Two steps from [if true then (Λx.true) 0 else false] to [true]. *)
Example reds_if_beta :
  reds [] (tif (ty_ren S TBool) ttrue (papp refl_true d0) tfalse) ttrue TBool.
Proof.
  assert (Hp : has_ty [] (papp refl_true d0) TBool)
    by exact (T_papp [] TBool ttrue ttrue refl_true d0 refl_true_typed).
  apply reds_step with (papp refl_true d0).
  - apply R_if_true; [apply W_bool, C_nil | apply T_true, C_nil | exact Hp
      | apply T_false, C_nil].
  - apply reds_step with ttrue;
      [exact (R_path_beta [] TBool ttrue ttrue ttrue d0 refl_true_typed) |].
    apply reds_refl, T_true, C_nil.
Qed.
