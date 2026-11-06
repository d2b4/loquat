(** The clauses of C4's gluing family (Gluing.v) between two closures at
    pointwise equal environments and equal stages, given the relations at
    their parts the same; and inversion of the family's derivations. The
    laws (GluingExt.v) read them. Part (n4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of Gluing.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Gluing, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.NbeRegular,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbePerLaws,
    CartesianUniverses.ReadingLaws, CartesianUniverses.NfOf,
    CartesianUniverses.NbePer, CartesianUniverses.NbeCtx,
    CartesianInterval.Decision, CartesianInterval.Stages,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision Stages Syntax.
From Loquat.CartesianUniverses Require Export Gluing.
From Loquat.CartesianUniverses Require Import NbeRegular NbeExtReadings NbePerIrrel NbePerLaws ReadingLaws NfOf
  NbePer NbeCtx.
Import ListNotations.

(** * Readings *)

Lemma rnormal_req a b : req a b -> rnormal a -> rnormal b.
Proof. intros [H1 H2]; destruct a, b; cbn in *; easy. Qed.

Lemma gnf_ext Gamma T u c c' : comp_eq c c' -> gnf Gamma T u c -> gnf Gamma T u c'.
Proof.
  intros E H m; destruct (H m) as [Hn Ht]; split; [exact (rnormal_req _ _ (E m dvar) Hn) |].
  intros t Ht'; apply Ht; rewrite (rnfo_req _ _ (E m dvar)); exact Ht'.
Qed.

Lemma tyof_ext A rho rho' delta delta' Gamma T : ceenv rho rho' -> seq delta delta' ->
  tyof A rho delta Gamma T -> tyof A rho' delta' Gamma T.
Proof.
  intros Er Ed (N & (m & Hm) & H); exists N; split; [exists m | exact H].
  rewrite <- (readback_ty_ext m A (cat rho m) (cat rho' m) delta delta'); [exact Hm | | exact Ed].
  intros k s; apply Er.
Qed.

Lemma tyof_iff A rho rho' delta delta' Gamma T : ceenv rho rho' -> seq delta delta' ->
  tyof A rho delta Gamma T <-> tyof A rho' delta' Gamma T.
Proof.
  intros Er Ed; split; apply tyof_ext; [exact Er | exact Ed | exact (ceenv_sym _ _ Er) | exact (seq_sym _ _ Ed)].
Qed.

Lemma cper_env_ext A rho rho' delta delta' x : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  cper A rho delta x x -> cper A rho' delta' x x.
Proof.
  intros Gr Gr' Er Ed (l & R & D & H); exists l, R; split; [| exact H].
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D Gr Gr) _ _ _ _ Gr' Gr' Er Ed Er Ed).
Qed.

Lemma cper_creg A rho delta x : cper A rho delta x x -> creg x.
Proof. intros (l & R & D & H); exact (proj1 (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ D H)). Qed.

(** * The clauses, between two closures *)

Lemma gty_same_sym P Q : gty_same P Q -> gty_same Q P.
Proof. intros H Gamma T; symmetry; apply H. Qed.

Lemma gtm_same_sym E F : gtm_same E F -> gtm_same F E.
Proof. intros H Gamma T u c; symmetry; apply H. Qed.

Lemma gty_same_by P P' Q Q' : gty_same P Q -> gty_same P' Q' -> gty_same Q Q' -> gty_same P P'.
Proof. intros H H' S Gamma T; rewrite (H Gamma T), (H' Gamma T); apply S. Qed.

Lemma gtm_same_by E E' F F' : gtm_same E F -> gtm_same E' F' -> gtm_same F F' -> gtm_same E E'.
Proof. intros H H' S Gamma T u c; rewrite (H Gamma T u c), (H' Gamma T u c); apply S. Qed.

Section Move.
  Variables (rho rho' : cenv) (delta delta' : stage).
  Hypothesis Gr : cereg rho.
  Hypothesis Gr' : cereg rho'.
  Hypothesis Er : ceenv rho rho'.
  Hypothesis Ed : seq delta delta'.

  Lemma gbase_move A Gamma T u c :
    gbase A rho delta Gamma T u c -> gbase A rho' delta' Gamma T u c.
  Proof.
    intros (Rc & Hu & Ht); split; [exact Rc | split; [exact Hu |]].
    exact (tyof_ext _ _ _ _ _ _ _ Er Ed Ht).
  Qed.

  Lemma cper_part A xi x :
    cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
    cper A (cenv_ren xi (cenv_shift dvar rho')) (dcomp dvar delta') x x.
  Proof.
    apply cper_env_ext.
    - exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
    - exact (cereg_ren _ _ (cereg_shift _ _ Gr')).
    - exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er)).
    - exact (dcomp_seq _ _ _ _ (seq_refl _) Ed).
  Qed.
End Move.

Section Parts.
  Variables (rho rho' : cenv) (delta delta' : stage).
  Hypothesis Gr : cereg rho.
  Hypothesis Gr' : cereg rho'.
  Hypothesis Er : ceenv rho rho'.
  Hypothesis Ed : seq delta delta'.

  (** A renamed part back at the first closure. *)
  Let back A xi x := cper_part rho' rho delta' delta Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi x.

  Lemma gfam_move A PA EA PB PA' EA' PB' Gamma T1 T2 :
    (forall xi, gty_same (PA xi dvar) (PA' xi dvar)) ->
    (forall xi tau, gtm_same (EA xi tau) (EA' xi tau)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gty_same (PB xi dvar x) (PB' xi dvar x)) ->
    gfam A rho delta PA EA PB Gamma T1 T2 -> gfam A rho' delta' PA' EA' PB' Gamma T1 T2.
  Proof.
    intros SA SE SB H xi Delta Hxi HD; destruct (H xi Delta Hxi HD) as [H1 H2]; split.
    - exact (proj1 (SA _ _ _) H1).
    - intros b x Hx Hb; pose proof (back _ _ _ Hx) as Hx'.
      apply (proj1 (SB _ _ Hx' _ _)), (H2 b x Hx'); intros tau; apply (proj2 (SE _ _ _ _ _ _)), Hb.
  Qed.

  Lemma gpair_move K A C PA EA PB PA' EA' PB' Gamma T :
    (forall xi, gty_same (PA xi dvar) (PA' xi dvar)) ->
    (forall xi tau, gtm_same (EA xi tau) (EA' xi tau)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gty_same (PB xi dvar x) (PB' xi dvar x)) ->
    gpair_ty K A rho delta PA EA PB C Gamma T -> gpair_ty K A rho' delta' PA' EA' PB' C Gamma T.
  Proof.
    intros SA SE SB (Ht & T1 & T2 & E1 & Hf); split; [exact (tyof_ext _ _ _ _ _ _ _ Er Ed Ht) |].
    exists T1, T2; split; [exact E1 | exact (gfam_move _ _ _ _ _ _ _ _ _ _ SA SE SB Hf)].
  Qed.

  Lemma gpi_move A B PA EA PB EB PA' EA' PB' EB' Gamma T u c :
    (forall xi, gty_same (PA xi dvar) (PA' xi dvar)) ->
    (forall xi tau, gtm_same (EA xi tau) (EA' xi tau)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gty_same (PB xi dvar x) (PB' xi dvar x)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gtm_same (EB xi dvar x) (EB' xi dvar x)) ->
    gpi_tm A B rho delta PA EA PB EB Gamma T u c -> gpi_tm A B rho' delta' PA' EA' PB' EB' Gamma T u c.
  Proof.
    intros SA SE SB SF (Hb0 & T1 & T2 & E1 & Hf & H); split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb0) |].
    exists T1, T2; split; [exact E1 | split; [exact (gfam_move _ _ _ _ _ _ _ _ _ _ SA SE SB Hf) |]].
    intros xi Delta Hxi HD b x Hx Hb; pose proof (back _ _ _ Hx) as Hx'.
    apply (proj1 (SF _ _ Hx' _ _ _ _)), (H xi Delta Hxi HD b x Hx').
    intros tau; apply (proj2 (SE _ _ _ _ _ _)), Hb.
  Qed.

  Lemma gsigma_move A B PA EA PB EB PA' EA' PB' EB' Gamma T u c :
    (forall xi, gty_same (PA xi dvar) (PA' xi dvar)) ->
    (forall xi tau, gtm_same (EA xi tau) (EA' xi tau)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gty_same (PB xi dvar x) (PB' xi dvar x)) ->
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gtm_same (EB xi dvar x) (EB' xi dvar x)) ->
    gsigma_tm A B rho delta PA EA PB EB Gamma T u c -> gsigma_tm A B rho' delta' PA' EA' PB' EB' Gamma T u c.
  Proof.
    intros SA SE SB SF (Hb0 & T1 & T2 & E1 & Hf & Hx & H1 & H2);
      split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb0) |].
    exists T1, T2; split; [exact E1 | split; [exact (gfam_move _ _ _ _ _ _ _ _ _ _ SA SE SB Hf) | split; [| split]]].
    - exact (cper_part _ _ _ _ Gr Gr' Er Ed _ _ _ Hx).
    - exact (proj1 (SE _ _ _ _ _ _) H1).
    - exact (proj1 (SF _ _ Hx _ _ _ _) H2).
  Qed.

  Lemma guniv_move G j Gamma T u c :
    guniv_tm G j rho delta Gamma T u c -> guniv_tm G j rho' delta' Gamma T u c.
  Proof.
    intros (Hb0 & H1 & H2); split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb0) | split; [| exact H2]].
    intros m t Hr; apply (H1 m t); rewrite <- Hr; apply readback_ext.
    - intros k s; apply Er.
    - exact Ed.
    - intros s; apply req_refl.
  Qed.

  Lemma gpath_parts_move a0 a1 PA EA PA' EA' Gamma T1 t0 t1 :
    (forall r, gty_same (PA dvar r) (PA' dvar r)) ->
    (forall Gamma T t, EA dvar d0 Gamma T t (ceval a0 rho delta) -> EA' dvar d0 Gamma T t (ceval a0 rho' delta')) ->
    (forall Gamma T t, EA dvar d1 Gamma T t (ceval a1 rho delta) -> EA' dvar d1 Gamma T t (ceval a1 rho' delta')) ->
    gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 -> gpath_parts a0 a1 rho' delta' PA' EA' Gamma T1 t0 t1.
  Proof.
    intros SA S0 S1 (HL & H0 & H1); split; [| split].
    - intros r; exact (proj1 (SA r _ _) (HL r)).
    - exact (S0 _ _ _ H0).
    - exact (S1 _ _ _ H1).
  Qed.

  Lemma gglue_parts_move a f PB PT EF PB' PT' EF' Gamma T' f' B' :
    gty_same PB PB' ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> gty_same (PT sigma) (PT' sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall Gamma T u,
       EF sigma Gamma T u (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) ->
       EF' sigma Gamma T u (ceval f (cenv_shift sigma rho') (dcomp sigma delta'))) ->
    gglue_parts a f rho delta PB PT EF Gamma T' f' B' -> gglue_parts a f rho' delta' PB' PT' EF' Gamma T' f' B'.
  Proof.
    intros SB ST SF [HB H]; split; [exact (proj1 (SB _ _) HB) |].
    intros sigma Hs.
    assert (Hs' : decide [] (csubst (dcomp sigma delta) a) = true)
      by (rewrite (csubst_ext _ _ a (dcomp_seq _ _ _ _ (seq_refl _) Ed)); exact Hs).
    destruct (H sigma Hs') as [H1 H2]; split; [exact (proj1 (ST _ Hs' _ _) H1) | exact (SF _ Hs' _ _ _ H2)].
  Qed.
End Parts.

(** * Inversion *)

Section Inversion.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).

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

  Lemma glu_glue_inv a T f B rho delta P E : glu_ l G (TGlue a T f B) rho delta P E ->
    (decide [] (csubst delta a) = true /\ glu_ l G T rho delta P E) \/
    (decide [] (csubst delta a) = false /\ exists PB EB PT ET PF EF,
      glu_ l G B rho delta PB EB /\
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

