(** The reduction of C1b: a typed weak-head reduction of terms, with
    examples.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–4), whose typed and
    deterministic weak-head reduction [Γ ⊢ u ≻ v : A] for De Morgan
    cubical type theory is adapted to C1b's Cartesian [com] and
    booleans.

    [red φ Γ t t' A] is the paper's [Γ ⊢ t ≻ t' : A], with the
    cofibrations [φ] of the context apart. It has the paper's
    conversion rule; β-reduction and congruence for [if] (the paper's
    [natrec]) and for path application; reduction of [com] by its type,
    as the paper's [comp]; and the paper's rule for systems, for a
    binary [tsplit]: the left branch when [φ] entails its cofibration,
    otherwise the right one when [φ] entails its own. Departures:
    - [com] in [bool] follows the paper's rules for [comp] in [N] at
      zero: [com] reduces to [true] when its base is [true] and its
      tube equals [true], to [false] likewise, and otherwise reduces in
      its base.
    - [com] in a path type reduces to [com_path], the right side of
      C1b's equation (Angiuli et al., MSCS 2021, §2.10, p. 447), the
      Cartesian form of the paper's rule for [comp] in [Path].
    - Congruence for [if] gives the type at the term before the step,
      [C[u/x]], where the paper's [natrec] rule gives [C[u'/x]]; the
      two are judgmentally equal, and this one is what C1b's
      congruence rule gives.
    - Head rules take the typing of the redex as premise, where the
      paper lists the typing of its parts; for [com], whose redex
      typing does not give the part [true] at [Γ], the rules take the
      premises of [T_com].
    - Path types are dependent over their dimension, as C1b's typing
      has them, so the rules for path β and for congruence of path
      application give the line's type at [r], [A[r/i]], where the
      paper's [Path A u v], whose [A] does not depend on the
      dimension, gives [A] (p. 3).
    - C1b has no reduction of types: [bool] and path types are its
      only types, and both are introductions.

    System: CartesianPaths. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Examples.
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
  red [] [] (papp refl_true d1) ttrue TBool.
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
