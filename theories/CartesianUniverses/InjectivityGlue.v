(** Injectivity of C4's Glue types under no cofibration hypotheses, at
    cofibrations that do not hold: equal Glue types have equivalent
    cofibrations, equal bases, and fibers and equivalences equal under
    the cofibration ([glue_inj]), C3's [glue_eq] under no hypotheses.
    As Injectivity.v's, from normalization by evaluation, with no
    inversion of type equality: a Glue type off its cofibration reads
    as a Glue type at the canonical form of its cofibration, whose
    parts are normal forms of its own parts at the faces of the
    cofibration ([nbety_glue_parts]: the gluing at the identity
    substitution, GluingGlueAt.v's [gglue_given_clause], relates them
    by GluingPartsGlue.v's [gglue_parts_read]). Equal types read alike,
    so the canonical forms agree, which makes the cofibrations
    equivalent (FacesCanon.v's [ccanon_cut]) and their faces the same,
    and parts with the same normal forms are equal (NfOfUnique.v's
    [nf_of_unique_all]). Parts (e3d3d3b1) and (e3d3d3b2) of C4's Dec
    (docs/plans/c4-dec.md); the parts under hypotheses are part
    (e3d3d3b3).

    Source: Written here, following C3's Injectivity.v
    (CartesianCircle), its [glue_eq], proved there by inversion of type
    equality (HypInversion.v's [glue_inv_prime]), and C4's
    Injectivity.v's [pi_inj].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Import Presupposition Soundness NfOfUnique GluingPartsGlue GluingGlueGenv GluingFundamental NbeSemComplete.
Import ListNotations.

(** * Readings of Glue types *)

(** A Glue type off its cofibration reads as a Glue type at the
    canonical form of its cofibration, whose parts are normal forms of
    its own parts at the faces of the cofibration. *)
Lemma nbety_glue_parts Gamma c T f B N : wf_ty [] Gamma (TGlue c T f B) -> ~ entails [] c ->
  nbety Gamma (TGlue c T f B) N ->
  exists S' s X, N = TGlue (ccanon c) S' s X /\ nfglue_of Gamma c T f B (faces c) S' s X.
Proof.
  intros HW Nc R.
  destruct (wf_glue_inv _ _ _ _ _ _ HW) as (HB & HT & Hf).
  pose proof (genv_vars _ (wf_ty_wf_ctx _ _ _ HW) (fun k => k) _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ HW)) as Hg.
  set (rho := cenv_ctx Gamma (fun k => k)) in Hg.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  destruct (gglue_setup _ _ _ _ _ _ HW (gsem_ty_of _ _ _ HB) (gsem_ty_of _ _ _ HT) (gsem_tm_of _ _ _ _ Hf))
    as (Tf & IF & l & Hl).
  destruct (Hl l (le_n l)) as (Ib & It & Ie).
  pose proof (gglue_given_genv _ _ _ _ _ _ _ Tf It Ie IF _ _ _ _ Hg) as Hv.
  pose proof (Ib _ _ _ _ Hg) as IB.
  assert (EB : ty_subst (fun n => var n) (ty_dsubst dvar B) = B) by (rewrite ty_dsubst_id, ty_subst_id; reflexivity).
  assert (Ef : tm_subst (fun n => var n) (tm_dsubst dvar f) = f) by (rewrite tm_dsubst_id, tm_subst_id; reflexivity).
  rewrite ?ty_dsubst_id, ?ty_subst_id in Hv, IB; rewrite EB, Ef in Hv.
  assert (Hoff : decide [] (csubst dvar c) = false)
    by (rewrite csubst_id; exact (Bool.not_true_is_false _ (fun H => Nc (decide_sound _ _ H)))).
  destruct (gglue_given_clause _ _ _ _ _ _ _ _ _ _ _ Gr Hv IB) as (DB & DT & _ & Hp & _).
  rewrite csubst_id in Hp.
  destruct (gglue_parts_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff DB DT HW R Hp) as (S' & s & X & E & Ng).
  rewrite csubst_id in E, Ng; exists S', s, X; exact (conj E Ng).
Qed.

(** * Under no hypotheses *)

Theorem glue_inj Gamma c T f B c' T' f' B' : ~ entails [] c -> ~ entails [] c' ->
  ty_eq [] Gamma (TGlue c T f B) (TGlue c' T' f' B') ->
  entails [c] c' /\ entails [c'] c /\ ty_eq [] Gamma B B' /\ ty_eq [c] Gamma T T' /\
  ty_eq [c] Gamma (equiv T B) (equiv T' B') /\ tm_eq [c] Gamma f f' (equiv T B).
Proof.
  intros Nc Nc' E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (nfty_of_normty _ _ HP) as (N & R & _), (nfty_of_normty _ _ HP') as (N' & R' & _).
  rewrite <- (nbety_unique _ _ _ _ _ E R R') in R'.
  destruct (nbety_glue_parts _ _ _ _ _ _ HP Nc R) as (S1 & s1 & X & -> & G).
  destruct (nbety_glue_parts _ _ _ _ _ _ HP' Nc' R') as (S2 & s2 & X' & EN & G').
  injection EN as Ec <- <- <-.
  pose proof (Bool.not_true_is_false _ (fun H => Nc (decide_sound _ _ H))) as Hc.
  pose proof (Bool.not_true_is_false _ (fun H => Nc' (decide_sound _ _ H))) as Hc'.
  rewrite (faces_equiv _ _ (ccanon_cut _ _ Hc' Hc (eq_sym Ec)) (ccanon_cut _ _ Hc Hc' Ec)) in G'.
  destruct (proj1 (proj2 (proj2 (proj2 nf_of_unique_all))) _ _ _ _ _ _ _ _ _ G _ _ _ _ G')
    as (H1 & H2 & EB & ET & Ef & _).
  destruct (wf_glue_inv _ _ _ _ _ _ HP) as (HB & HT & _).
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB _ (cof_le_tl [] c)) as HBc.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB _ (cof_le_tl [] c)) as EBc.
  repeat split; try assumption; exact (equiv_eq _ _ _ _ _ _ HT HBc ET EBc).
Qed.

(** * Examples *)

(** Glue types of the booleans at [i = 0] are equal only at equal
    bases. *)
Example glue_base_inj f f' B B' :
  ty_eq [] [] (TGlue (ceq (dvar 0) d0) TBool f B) (TGlue (ceq (dvar 0) d0) TBool f' B') -> ty_eq [] [] B B'.
Proof.
  assert (N : ~ entails [] (ceq (dvar 0) d0)) by (intros H; discriminate (decide_complete _ _ H)).
  intros E; exact (proj1 (proj2 (proj2 (glue_inj _ _ _ _ _ _ _ _ _ N N E)))).
Qed.

(** And their equivalences are equal at [i = 0]. *)
Example glue_equiv_inj f f' B B' :
  ty_eq [] [] (TGlue (ceq (dvar 0) d0) TBool f B) (TGlue (ceq (dvar 0) d0) TBool f' B') ->
  tm_eq [ceq (dvar 0) d0] [] f f' (equiv TBool B).
Proof.
  assert (N : ~ entails [] (ceq (dvar 0) d0)) by (intros H; discriminate (decide_complete _ _ H)).
  intros E; exact (proj2 (proj2 (proj2 (proj2 (proj2 (glue_inj _ _ _ _ _ _ _ _ _ N N E)))))).
Qed.
