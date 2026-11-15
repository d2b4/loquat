(** Inversion of the derivations of C5's gluing family (Gluing.v) at each type
    former. The laws (GluingExt.v) read them. Part (n5d2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingInversion.v
    (CartesianUniverses), with the inversions at C5's new clauses.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Gluing.
Import ListNotations.

(** * Inversion *)

Section Inversion.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).

  Lemma glu_bool_inv rho delta P E : glu_ l G TBool rho delta P E ->
    gty_same P (tyof TBool rho delta) /\
    gtm_same E (fun Gamma T u c => gbase TBool rho delta Gamma T u c /\ gnf Gamma TBool u c).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_s1_inv rho delta P E : glu_ l G TS1 rho delta P E ->
    gty_same P (tyof TS1 rho delta) /\
    gtm_same E (fun Gamma T u c => gbase TS1 rho delta Gamma T u c /\ gs1 Gamma u c).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_nat_inv rho delta P E : glu_ l G TNat rho delta P E ->
    gty_same P (tyof TNat rho delta) /\
    gtm_same E (fun Gamma T u c => gbase TNat rho delta Gamma T u c /\ gnf Gamma TNat u c).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_empty_inv rho delta P E : glu_ l G TEmpty rho delta P E ->
    gty_same P (tyof TEmpty rho delta) /\
    gtm_same E (fun Gamma T u c => gbase TEmpty rho delta Gamma T u c /\ gnf Gamma TEmpty u c).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_unit_inv rho delta P E : glu_ l G TUnit rho delta P E ->
    gty_same P (tyof TUnit rho delta) /\
    gtm_same E (fun Gamma T u c => gbase TUnit rho delta Gamma T u c /\ gnf Gamma TUnit u c).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_univ_inv j rho delta P E : glu_ l G (TU j) rho delta P E ->
    gty_same P (tyof (TU j) rho delta) /\ gtm_same E (guniv_tm G j rho delta).
  Proof. inversion 1; subst; split; assumption. Qed.

  Lemma glu_pi_inv A B rho delta P E : glu_ l G (TPi A B) rho delta P E ->
    exists PA EA PB EB,
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) /\
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) /\
    gty_same P (gpair_ty TPi A rho delta PA EA PB (TPi A B)) /\
    gtm_same E (gpi_tm A B rho delta PA EA PB EB).
  Proof. inversion 1; subst; exists PA, EA, PB, EB; split; [assumption | split; [assumption | split; assumption]]. Qed.

  Lemma glu_sigma_inv A B rho delta P E : glu_ l G (TSigma A B) rho delta P E ->
    exists PA EA PB EB,
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) /\
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) /\
    gty_same P (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) /\
    gtm_same E (gsigma_tm A B rho delta PA EA PB EB).
  Proof. inversion 1; subst; exists PA, EA, PB, EB; split; [assumption | split; [assumption | split; assumption]]. Qed.

  Lemma glu_path_inv A a0 a1 rho delta P E : glu_ l G (TPath A a0 a1) rho delta P E ->
    exists PA EA,
    (forall sigma r, glu_ l G A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
                       (PA sigma r) (EA sigma r)) /\
    gty_same P (gpath_ty A a0 a1 rho delta PA EA) /\
    gtm_same E (gpath_tm A a0 a1 rho delta PA EA).
  Proof. inversion 1; subst; exists PA, EA; split; [assumption | split; assumption]. Qed.

  Lemma glu_sum_inv A B rho delta P E : glu_ l G (TSum A B) rho delta P E ->
    exists PA EA PB EB,
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) /\
    (forall xi sigma, glu_ l G B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PB xi sigma) (EB xi sigma)) /\
    gty_same P (gsum_ty A B rho delta PA PB) /\
    gtm_same E (gsum_tm A B rho delta PA EA PB EB).
  Proof. inversion 1; subst; exists PA, EA, PB, EB; split; [assumption | split; [assumption | split; assumption]]. Qed.

  Lemma glu_id_inv A a0 a1 rho delta P E : glu_ l G (TId A a0 a1) rho delta P E ->
    exists PA EA PP EP,
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) /\
    (forall xi sigma, glu_ l G (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                        (dcomp sigma delta) (PP xi sigma) (EP xi sigma)) /\
    gty_same P (gid_ty A a0 a1 rho delta PA EA PP) /\
    gtm_same E (gid_tm A a0 a1 rho delta PA EA PP EP).
  Proof. inversion 1; subst; exists PA, EA, PP, EP; split; [assumption | split; [assumption | split; assumption]]. Qed.

  Lemma glu_glue_inv a T f B rho delta P E : glu_ l G (TGlue a T f B) rho delta P E ->
    (decide [] (csubst delta a) = true /\ glu_ l G T rho delta P E) \/
    (decide [] (csubst delta a) = false /\ exists PB EB PT ET PF EF,
      (forall sigma, glu_ l G B (cenv_shift sigma rho) (dcomp sigma delta) (PB sigma) (EB sigma)) /\
      (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
         glu_ l G T (cenv_shift sigma rho) (dcomp sigma delta) (PT sigma) (ET sigma)) /\
      (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
         glu_ l G (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta) (PF sigma) (EF sigma)) /\
      gty_same P (gglue_ty a T f B rho delta PB PT EF) /\
      gtm_same E (gglue_tm a T f B rho delta PB EB PT EF)).
  Proof.
    inversion 1; subst; [right | left; now split].
    split; [assumption |]; exists PB, EB, PT, ET, PF, EF.
    split; [assumption | split; [assumption | split; [assumption | split; assumption]]].
  Qed.

  Lemma glu_el_inv t rho delta P E : glu_ l G (TEl t) rho delta P E ->
    (exists A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 /\
       glu_ l G A1 (ccode_env (ceval t rho delta) dvar) delta1 P E) \/
    (exists e, ccne (ceval t rho delta) dvar e /\ gty_same P (tyof (TEl t) rho delta) /\
       gtm_same E (fun Gamma T u c => gbase (TEl t) rho delta Gamma T u c /\ gnf Gamma T u c)).
  Proof.
    inversion 1; subst; [left; exists A1, delta1; split; assumption | right; exists e; split; [assumption | split; assumption]].
  Qed.
End Inversion.

