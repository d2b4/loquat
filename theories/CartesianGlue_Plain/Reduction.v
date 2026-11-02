(** The reduction of C2-Plain: a typed weak-head reduction of the
    fragment's terms, with examples of its rules for Glue.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–3; Glue, p. 3), whose typed
    and deterministic weak-head reduction [Γ ⊢ u ≻ v : A] C2's
    [Reduction.v] adapts; C2's rules for the formers of the fragment.

    [red φ Γ t t' A] is the paper's [Γ ⊢ t ≻ t' : A], with the
    cofibrations [φ] of the context apart. It has the paper's
    conversion rule; β-reduction and congruence for [if] (the paper's
    [natrec]); the rules of Glue; and the paper's rule for systems, for
    a binary [tsplit]. The departures of C2's rules for these formers
    are kept: congruence for [if] gives the type at the term before the
    step; its head rules and those of systems take the typing of the
    redex as premise; the step of [glue] on its cofibration is taken at
    the Glue type, since types do not reduce; and [unglue] reduces off
    its cofibration only when [φ] does not entail it. Departures from
    C2, those of the fragment's typing (Typing.v):
    - No Π, Σ, path types or Kan composition, and so none of their
      rules.
    - The function [f] of an equivalence [qeqv f g] acts by
      substitution: [unglue a (qeqv f g) h] where [a] holds reduces to
      [f[h/x]], where C2's reduces to [equiv_fun e] applied to [h].
    - The congruence of [unglue] asks that its Glue type be a type, as
      [T_unglue] does.

    System: CartesianGlue_Plain. Layer: specification.
    Dependencies: CartesianGlue_Plain.Examples, CartesianInterval.Semantics,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianGlue_Plain Require Export Examples.
Import ListNotations.

(** * The relation *)

Inductive red (phi : list cof) (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| R_conv t t' A B :
    red phi Gamma t t' A -> ty_eq phi Gamma A B -> red phi Gamma t t' B
(* Booleans *)
| R_if_true C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    red phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| R_if_false C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    red phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
| R_if C u u' v1 v2 :
    wf_ty phi (TBool :: Gamma) C ->
    has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    red phi Gamma u u' TBool ->
    red phi Gamma (tif C u v1 v2) (tif C u' v1 v2) (ty_subst1 u C)
(* Glue *)
| R_glue_face a T e B t u :
    has_ty phi Gamma (glue a t u) (TGlue a T e B) -> entails phi a ->
    red phi Gamma (glue a t u) t (TGlue a T e B)
| R_unglue_beta a T f g B t u :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (tm_subst1 t f) u B -> ~ entails phi a ->
    red phi Gamma (unglue a (qeqv f g) (glue a t u)) u B
| R_unglue_face a T f g B h :
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) -> entails phi a ->
    red phi Gamma (unglue a (qeqv f g) h) (tm_subst1 h f) B
| R_unglue a T f g B h h' :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    red phi Gamma h h' (TGlue a T (qeqv f g) B) -> ~ entails phi a ->
    red phi Gamma (unglue a (qeqv f g) h) (unglue a (qeqv f g) h') B
(* Systems *)
| R_split_l A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    red phi Gamma (tsplit a t b u) t A
| R_split_r A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> ~ entails phi a -> entails phi b ->
    red phi Gamma (tsplit a t b u) u A.

(** Sequences of steps, each at the type of the first term. *)
Inductive reds (phi : list cof) (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| reds_refl t A : has_ty phi Gamma t A -> reds phi Gamma t t A
| reds_step t u v A :
    red phi Gamma t u A -> reds phi Gamma u v A -> reds phi Gamma t v A.

(** * Examples *)

(** The cofibration [i = 0] of [Examples.v] fails in the empty context:
    [i := 1] does not satisfy it. *)
Lemma not_entails_c_i0 : ~ entails [] c_i0.
Proof.
  intros H; apply Semantics.entails_sound in H.
  specialize (H (fun _ => d1) (fun c Hc => match Hc with end)); discriminate H.
Qed.

(** Under [i = 0], [b = glue (i = 0 ↦ true)(true)] reduces to its
    part. *)
Example red_b_true_face :
  red [c_i0] [] b_true ttrue (glue_id (var 0)).
Proof.
  apply R_glue_face; [apply (has_ty_b_true _ 0), (has_ty_var_bool _ 1); auto
  | apply E_hyp, in_eq].
Qed.

(** Off it, [unglue] of [b] reduces to its base [true]. *)
Example red_unglue_b_true :
  red [] [] (unglue c_i0 (qeqv (var 0) (var 0)) b_true) ttrue TBool.
Proof.
  apply (R_unglue_beta _ _ _ TBool); [apply (wf_glue_id _ 0), (has_ty_var_bool _ 1); auto
  | apply T_true, C_nil | apply T_true, C_nil
  | apply E_refl, T_true, C_nil | exact not_entails_c_i0].
Qed.

(** Under [i = 0], [unglue] of a variable of the Glue type applies the
    equivalence's function, the identity, to it. *)
Example red_unglue_face :
  red [c_i0] [glue_id (var 0)] (unglue c_i0 (qeqv (var 0) (var 0)) (var 0))
    (var 0) TBool.
Proof.
  change (var 0) with (tm_subst1 (var 0) (var 0)) at 2.
  apply (R_unglue_face _ _ _ TBool); [| apply E_hyp, in_eq].
  apply T_var; [apply C_cons; [apply C_nil |] | exact (in_here [] (glue_id (var 0)))].
  apply (wf_glue_id _ 0), (has_ty_var_bool _ 1); auto.
Qed.
