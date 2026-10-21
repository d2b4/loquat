(** An untyped weak-head reduction of C1c's terms, for the model of
    closed terms over the two-point interval: β and congruence for the
    eliminators, Kan composition by its tube when its cofibration holds
    and otherwise by its type, and systems by their cofibrations; its
    determinism, and examples.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–4), whose typed weak-head
    reduction C1c's [Reduction.v] restates; here without types, for
    the model of [Model.v]. Departures from [Reduction.v]:
    - A step has no typing premises and no context: the model reduces
      terms whose dimensions are the constants 0 and 1, where every
      cofibration holds or fails, so a cofibration is decided by its
      satisfaction under the identity, C1a's [sat dvar], where the
      typed rules ask for entailment.
    - [com] whose cofibration holds reduces to its tube at [r'], C1c's
      equation [E_com_tube]; otherwise it reduces by its type, and in
      [bool] to its base, which the model may do since it has only the
      points 0 and 1 (C1b's [Model.v] reads [com] in [bool] alike).

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.Examples, CartesianInterval.Semantics,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Semantics.
From Loquat.CartesianPiSigma Require Export Examples.
Import ListNotations.

(** * The relation *)

Inductive whstep : tm -> tm -> Prop :=
(* Booleans *)
| WH_if_true C v1 v2 : whstep (tif C ttrue v1 v2) v1
| WH_if_false C v1 v2 : whstep (tif C tfalse v1 v2) v2
| WH_if C u u' v1 v2 :
    whstep u u' -> whstep (tif C u v1 v2) (tif C u' v1 v2)
(* Π and Σ *)
| WH_app_beta t u : whstep (app (lam t) u) (tm_subst1 u t)
| WH_app t t' u : whstep t t' -> whstep (app t u) (app t' u)
| WH_fst_beta u v : whstep (fst (pair u v)) u
| WH_snd_beta u v : whstep (snd (pair u v)) v
| WH_fst t t' : whstep t t' -> whstep (fst t) (fst t')
| WH_snd t t' : whstep t t' -> whstep (snd t) (snd t')
(* Paths *)
| WH_path_beta t r : whstep (papp (plam t) r) (tm_dsubst1 r t)
| WH_papp t t' r : whstep t t' -> whstep (papp t r) (papp t' r)
(* The Kan operation, by its tube or by its type *)
| WH_com_tube A r r' a t b :
    sat dvar a -> whstep (com A r r' a t b) (tm_dsubst1 r' t)
| WH_com_bool r r' a t b :
    ~ sat dvar a -> whstep (com TBool r r' a t b) b
| WH_com_pi A B r r' a t b :
    ~ sat dvar a -> whstep (com (TPi A B) r r' a t b) (com_pi A B r r' a t b)
| WH_com_sigma A B r r' a t b :
    ~ sat dvar a ->
    whstep (com (TSigma A B) r r' a t b) (com_sigma A B r r' a t b)
| WH_com_path A a0 a1 r r' a t b :
    ~ sat dvar a ->
    whstep (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
(* Systems *)
| WH_split_l a t b u : sat dvar a -> whstep (tsplit a t b u) t
| WH_split_r a t b u :
    ~ sat dvar a -> sat dvar b -> whstep (tsplit a t b u) u.

Inductive whsteps : tm -> tm -> Prop :=
| whs_refl t : whsteps t t
| whs_step t u v : whstep t u -> whsteps u v -> whsteps t v.

(** A term that takes no step. *)
Definition whnf (t : tm) : Prop := forall u, ~ whstep t u.

(** * Determinism *)

Theorem whstep_det t u v : whstep t u -> whstep t v -> u = v.
Proof.
  intros H; revert v; induction H; intros w Hw; inversion Hw; subst;
    try reflexivity; try contradiction;
    try match goal with H : whstep _ _ |- _ => solve [inversion H] end;
    f_equal; auto.
Qed.

Lemma whnf_true : whnf ttrue.
Proof. intros u H; inversion H. Qed.

Lemma whnf_false : whnf tfalse.
Proof. intros u H; inversion H. Qed.

Lemma whnf_lam t : whnf (lam t).
Proof. intros u H; inversion H. Qed.

Lemma whnf_pair t u : whnf (pair t u).
Proof. intros v H; inversion H. Qed.

Lemma whnf_plam t : whnf (plam t).
Proof. intros u H; inversion H. Qed.

(** A step from a term that reduces to a normal form keeps it
    reducing to that form. *)
Lemma whsteps_step_inv t u v :
  whstep t u -> whsteps t v -> whnf v -> whsteps u v.
Proof.
  intros Hu Hv Hn; destruct Hv as [| t w v Hw Hv].
  - exfalso; exact (Hn _ Hu).
  - now rewrite (whstep_det _ _ _ Hu Hw).
Qed.

Lemma whsteps_trans t u v : whsteps t u -> whsteps u v -> whsteps t v.
Proof. induction 1; eauto using whsteps. Qed.

Lemma whsteps_nf_unique t v v' :
  whsteps t v -> whsteps t v' -> whnf v -> whnf v' -> v = v'.
Proof.
  intros H; revert v'; induction H as [t | t u v Hu Hv IH]; intros v' H' Hn Hn'.
  - destruct H' as [| t w v' Hw _]; [reflexivity | exfalso; exact (Hn _ Hw)].
  - apply IH; [| assumption..]; exact (whsteps_step_inv _ _ _ Hu H' Hn').
Qed.

(** * Congruence *)

Lemma whsteps_if C u u' v1 v2 :
  whsteps u u' -> whsteps (tif C u v1 v2) (tif C u' v1 v2).
Proof. induction 1; eauto using whsteps, whstep. Qed.

Lemma whsteps_app t t' u : whsteps t t' -> whsteps (app t u) (app t' u).
Proof. induction 1; eauto using whsteps, whstep. Qed.

Lemma whsteps_fst t t' : whsteps t t' -> whsteps (fst t) (fst t').
Proof. induction 1; eauto using whsteps, whstep. Qed.

Lemma whsteps_snd t t' : whsteps t t' -> whsteps (snd t) (snd t').
Proof. induction 1; eauto using whsteps, whstep. Qed.

Lemma whsteps_papp t t' r : whsteps t t' -> whsteps (papp t r) (papp t' r).
Proof. induction 1; eauto using whsteps, whstep. Qed.

(** * Examples *)

Lemma sat_cbot : ~ sat dvar cbot.
Proof. discriminate. Qed.

Lemma sat_ctop : sat dvar ctop.
Proof. reflexivity. Qed.

(** [if true then false else true] reduces to [false]. *)
Example whsteps_if_true : whsteps (tif TBool ttrue tfalse ttrue) tfalse.
Proof. eauto using whsteps, whstep. Qed.

(** [(λx.x) true] reduces to [true]. *)
Example whsteps_id_bool : whsteps (app id_bool ttrue) ttrue.
Proof. eapply whs_step; [apply WH_app_beta | apply whs_refl]. Qed.

(** Coercion of [true] along [bool] reduces to [true]: the false
    cofibration fails. *)
Example whstep_coe_true : whstep (coe TBool d0 d1 ttrue) ttrue.
Proof. apply WH_com_bool, sat_cbot. Qed.

(** [(true, Λ_.true).1 ≻ true]. *)
Example whstep_pair_refl_fst : whstep (fst pair_refl) ttrue.
Proof. apply WH_fst_beta. Qed.

(** A system whose left cofibration holds reduces to its left branch,
    and one whose left cofibration fails to its right one. *)
Example whstep_split :
  whstep (tsplit ctop ttrue cbot tfalse) ttrue /\
  whstep (tsplit cbot ttrue ctop tfalse) tfalse.
Proof.
  split; [apply WH_split_l, sat_ctop |].
  apply WH_split_r; [apply sat_cbot | apply sat_ctop].
Qed.
