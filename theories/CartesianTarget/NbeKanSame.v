(** The Kan predicate along the abstraction of a decoding moves along
    [clsame] ([ckan_at_abs_same]), the equivalence on closures by which
    the Kan clause at the decodings ([ukel], NbeKanClause.v) quantifies,
    so that its producers need give the predicate at one closure of a
    code only. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanSame.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeComEl SyntaxLaws NbeKanSb.
From Loquat.CartesianTarget Require Export NbeKanSim.
Import ListNotations.

(** Closures related by [clsame] have regular environments. *)
Lemma clsame_reg A rho delta A' rho' delta' : clsame A rho delta A' rho' delta' -> cereg rho /\ cereg rho'.
Proof. induction 1 as [| | | ? ? ? ? ? ? H | |]; try tauto; destruct H as (G & G' & _); tauto. Qed.

(** The Kan predicate along the abstraction of a decoding, with any base
    and tube, holds at a closure exactly when it holds at one related by
    [clsame]. *)
Theorem ckan_at_abs_same l A rho delta A1 rho1 delta1 : clsame A rho delta A1 rho1 delta1 ->
  forall u v A2 rho2, creg u -> creg v -> cereg rho2 ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta A)) A2 (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) rho2 dvar <->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta1 A1)) rho1) rho2 dvar.
Proof.
  induction 1 as [A rho delta rho' delta' G G' E Q | A rho delta rho' delta' G G' E Q
    | A rho delta A' rho' delta' G G' H | A rho delta A' rho' delta' H | A rho delta A' rho' delta' _ IH
    | A rho delta A1 rho1 delta1 A' rho' delta' _ IH1 _ IH2]; intros u v A2 rho2 Ru Rv G2.
  - split; intros K.
    + exact (ckan_at_abs_eq _ _ _ _ _ _ _ _ _ _ Ru Rv G G' G2 E Q K).
    + exact (ckan_at_abs_eq _ _ _ _ _ _ _ _ _ _ Ru Rv G' G G2 (ceenv_sym _ _ E) (fun n => eq_sym (Q n)) K).
  - rewrite <- (ty_dsubst_ext A _ _ Q); split; intros K.
    + exact (ckan_at_abs_cof _ _ _ _ _ _ _ _ Ru Rv G G' G2 E K).
    + exact (ckan_at_abs_cof _ _ _ _ _ _ _ _ Ru Rv G' G G2 (Logic.conj (proj2 E) (proj1 E)) K).
  - apply ckan_at_abs_sim; assumption.
  - apply ckan_at_abs_sb; assumption.
  - symmetry; apply IH; assumption.
  - rewrite (IH1 u v A2 rho2 Ru Rv G2); apply IH2; assumption.
Qed.

(** The same, for the predicate over the derivations of [teq], as the
    clause at the decodings states it. *)
Corollary ckan_rel_abs_same l A rho delta A1 rho1 delta1 : clsame A rho delta A1 rho1 delta1 ->
  forall u v A2 rho2, creg u -> creg v -> cereg rho2 ->
  ckan_rel (teq l) (ty_abs [] 2 (ty_dsubst delta A)) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) rho2 dvar <->
  ckan_rel (teq l) (ty_abs [] 2 (ty_dsubst delta1 A1)) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta1 A1)) rho1) rho2 dvar.
Proof.
  intros H u v A2 rho2 Ru Rv G2.
  rewrite <- (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv (proj1 (clsame_reg _ _ _ _ _ _ H))) G2),
    <- (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv (proj2 (clsame_reg _ _ _ _ _ _ H))) G2).
  apply ckan_at_abs_same; assumption.
Qed.
