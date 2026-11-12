(** Kan composition in the model of [Model.v]: [com] of related tubes
    and bases is related at the line's end, and equal to its base when
    it goes from a point to itself, by induction on the size of the
    line, through the cases of ModelCom.v, ModelComPi.v, ModelComSigma.v
    and ModelComPath.v.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, proved by induction on the type. Split
    from ModelCom.v, with no statement changed. Its [com_ok_all] relates
    the compositions of related data in related lines, as the theorem's
    (2) and (3) do, and a composition from a point to itself to its
    base, which the theorem has no counterpart of, but not a composition
    to its reduct, as (1) does (ModelCom.v's departures).

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelComPi ModelComSigma ModelComPath.
Import ListNotations.

(** * Every line *)

Theorem com_ok_all A : com_ok A.
Proof.
  induction A as [A IH] using ty_size_ind.
  intros A' a a' t t' b b' z z'; destruct (sat_dec dvar a) as [Ha | Ha];
    [now apply com_ok_tube |].
  destruct A; auto using com_ok_bool, com_ok_pi, com_ok_sigma, com_ok_path.
Qed.

(** The two halves of [com_ok], for use. *)
Corollary sem_com A A' a a' t t' b b' z z' :
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z') A) (com A (bdim z) (bdim z') a t b)
    (com A' (bdim z) (bdim z') a' t' b').
Proof. intros; apply (com_ok_all A A' a a' t t' b b' z z'); assumption. Qed.

Corollary sem_com_refl A A' a a' t t' b b' z :
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z) A) (com A (bdim z) (bdim z) a t b) b.
Proof. intros; apply (com_ok_all A A' a a' t t' b b' z z); assumption. Qed.

(** * Examples *)

(** Coercion of [true] along [bool], from 0 to 1, is related to
    itself. *)
Example sem_coe_true :
  sty TBool (coe TBool d0 d1 ttrue) (coe TBool d0 d1 ttrue).
Proof.
  exact (sem_com TBool TBool cbot cbot abort abort ttrue ttrue false true
           (fun _ => teq_bool) (iff_refl _) (fun H => False_ind _ (sat_cbot H))
           sty_true (fun H => False_ind _ (sat_cbot H))).
Qed.
