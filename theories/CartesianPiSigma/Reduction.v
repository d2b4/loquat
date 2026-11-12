(** The reduction of C1c: a typed weak-head reduction of terms, with
    examples.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–4), whose typed and
    deterministic weak-head reduction [Γ ⊢ u ≻ v : A] for De Morgan
    cubical type theory is adapted to C1c's Cartesian [com] and
    booleans; C1b's [Reduction.v] with the rules of Π and Σ, which are
    the paper's on p. 3.

    [red φ Γ t t' A] is the paper's [Γ ⊢ t ≻ t' : A], with the
    cofibrations [φ] of the context apart. It has the paper's
    conversion rule; β-reduction and congruence for [if] (the paper's
    [natrec]), for application, for the two projections and for path
    application; reduction of [com] by its type,
    as the paper's [comp]; and the paper's rule for systems, for a
    binary [tsplit]: the left branch when [φ] entails its cofibration,
    otherwise the right one when [φ] entails its own. Departures:
    - [com] in [bool] follows the paper's rules for [comp] in [N] at
      zero: [com] reduces to [true] when its base is [true] and its
      tube equals [true], to [false] likewise, and otherwise reduces in
      its base.
    - [com] in a path type reduces to [com_path], the right side of
      C1b's equation (Angiuli et al., MSCS 2021, §2.10, p. 447), the
      Cartesian form of the paper's rule for [comp] in [Path]; in a Π
      or Σ type, to [com_pi] or [com_sigma], the right sides of the
      equations of §2.9 (p. 446) and §2.8 (p. 445), the Cartesian forms
      of the paper's rules for [comp] in Π and Σ types (p. 4).
    - Congruence for [if] gives the type at the term before the step,
      [C[u/x]], where the paper's [natrec] rule gives [C[u'/x]], and
      congruence for the second projection [B[t.1/x]] where the paper
      gives [B[t'.1/x]]; the two are judgmentally equal, and these are
      what C1c's congruence rules give.
    - Head rules of [if], paths, [com] in Π, Σ and path types and
      systems take the typing of the redex as premise, where the paper
      lists the typing of its parts; for [com] in [bool], whose redex
      typing does not give the part [true] at [Γ], the rules take the
      premises of [T_com]. The β-rules of Π and Σ take the paper's
      premises and that [A] is a type, as C1c's equations do; that of
      the second projection also takes the typing of its redex at
      [B[u/x]], which C1c's rules give at [B[(u, v).1/x]], equal to it
      only by the functionality of substitution, not proved here.
    - Path types are dependent over their dimension, as C1c's typing
      has them, so the rules for path β and for congruence of path
      application give the line's type at [r], [A[r/i]], where the
      paper's [Path A u v], whose [A] does not depend on the
      dimension, gives [A] (p. 3).
    - C1c has no reduction of types: [bool], Π, Σ and path types are
      its only types, and all are introductions.

    System: CartesianPiSigma. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export Examples.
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
(* Π and Σ *)
| R_app_beta A B t u :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    red phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B)
| R_app A B t t' u :
    red phi Gamma t t' (TPi A B) -> has_ty phi Gamma u A ->
    red phi Gamma (app t u) (app t' u) (ty_subst1 u B)
| R_fst_beta A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    red phi Gamma (fst (pair u v)) u A
| R_snd_beta A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (snd (pair u v)) (ty_subst1 u B) ->
    red phi Gamma (snd (pair u v)) v (ty_subst1 u B)
| R_fst A B t t' :
    red phi Gamma t t' (TSigma A B) -> red phi Gamma (fst t) (fst t') A
| R_snd A B t t' :
    red phi Gamma t t' (TSigma A B) ->
    red phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B)
(* Paths *)
| R_path_beta A a0 a1 t r :
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    red phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A)
| R_papp A a0 a1 t t' r :
    red phi Gamma t t' (TPath A a0 a1) ->
    red phi Gamma (papp t r) (papp t' r) (ty_dsubst1 r A)
(* The Kan operation, by its type *)
| R_com_true r r' a t :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma ttrue TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) ttrue TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    red phi Gamma (com TBool r r' a t ttrue) ttrue TBool
| R_com_false r r' a t :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma tfalse TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) tfalse TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    red phi Gamma (com TBool r r' a t tfalse) tfalse TBool
| R_com_bool r r' a t b b' :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma b TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b TBool ->
    red phi Gamma b b' TBool ->
    red phi Gamma (com TBool r r' a t b) (com TBool r r' a t b') TBool
| R_com_path A a0 a1 r r' a t b :
    has_ty phi Gamma (com (TPath A a0 a1) r r' a t b)
      (ty_dsubst1 r' (TPath A a0 a1)) ->
    red phi Gamma (com (TPath A a0 a1) r r' a t b)
      (com_path A a0 a1 r r' a t b) (ty_dsubst1 r' (TPath A a0 a1))
| R_com_pi A B r r' a t b :
    has_ty phi Gamma (com (TPi A B) r r' a t b)
      (ty_dsubst1 r' (TPi A B)) ->
    red phi Gamma (com (TPi A B) r r' a t b)
      (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B))
| R_com_sigma A B r r' a t b :
    has_ty phi Gamma (com (TSigma A B) r r' a t b)
      (ty_dsubst1 r' (TSigma A B)) ->
    red phi Gamma (com (TSigma A B) r r' a t b)
      (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B))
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

(** [if true then false else true ≻ false]. *)
Example red_if_true :
  red [] [] (tif TBool ttrue tfalse ttrue) tfalse TBool.
Proof.
  apply (R_if_true [] [] TBool).
  apply (T_if [] [] TBool); [apply W_bool, ctx_bool | apply true_closed | |];
    apply T_false || apply T_true; apply C_nil.
Qed.

(** [(Λx.true) 1 ≻ true]. *)
Example red_refl_true_beta :
  red [] [] (papp (plam ttrue) d1) ttrue TBool.
Proof. exact (R_path_beta [] [] TBool ttrue ttrue ttrue d1 refl_true_typed). Qed.

(** Coercion of [true] along [bool] reduces to [true]: its tube is
    [true] under the false cofibration. *)
Example red_coe_true : red [] [] (coe TBool d0 d1 ttrue) ttrue TBool.
Proof.
  assert (Hbot : forall phi, entails (cshift cbot :: phi) cbot)
    by (intros; apply E_hyp; now left).
  apply R_com_true.
  - apply W_bool, C_nil.
  - apply T_abort; [apply Hbot | apply W_bool, C_nil].
  - apply true_closed.
  - apply E_sym, E_absurd; [apply E_hyp; now left | apply true_closed].
  - apply E_sym, E_absurd; [apply Hbot | apply T_true, C_nil].
Qed.

(** [(λx.x) true ≻ true]. *)
Example red_id_bool_beta : red [] [] (app id_bool ttrue) ttrue TBool.
Proof.
  exact (R_app_beta [] [] TBool TBool (var 0) ttrue (ty_bool_closed [])
           (var0_bool []) (true_closed [])).
Qed.

(** [(true, Λ_.true).1 ≻ true]. *)
Example red_pair_refl_fst : red [] [] (fst pair_refl) ttrue TBool.
Proof.
  exact (R_fst_beta [] [] TBool _ ttrue (plam ttrue) (ty_bool_closed [])
           path_var_typed (true_closed []) refl_true_typed).
Qed.

(** Coercion in [bool × bool] reduces to the pair of the paper's
    equation. *)
Example red_coe_sigma :
  red [] [] (coe sigma_bool d0 d1 (pair ttrue tfalse))
    (com_sigma TBool TBool d0 d1 cbot abort (pair ttrue tfalse)) sigma_bool.
Proof. exact (R_com_sigma [] [] TBool TBool d0 d1 cbot abort _ coe_sigma_typed). Qed.

(** A system whose left cofibration holds reduces to its left branch. *)
Example red_split_l :
  red [] [] (tsplit ctop ttrue cbot tfalse) ttrue TBool.
Proof.
  assert (Hbot : entails [cbot; ctop] cbot) by (apply E_hyp; now left).
  apply R_split_l; [| apply Entailment.E_refl].
  apply T_split; [apply E_or_l, Entailment.E_refl | apply ty_bool_closed
    | apply true_closed | apply T_false, C_nil |].
  apply (E_trans _ _ _ abort); [| apply E_sym];
    apply E_absurd; auto using true_closed, T_false, C_nil.
Qed.
