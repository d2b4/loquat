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
    [nf_of_unique_all]). Under hypotheses that entail the equations of
    a unifier that makes them hold, as pointed ones do (Pointed.v), and
    that entail neither cofibration, the parts are compared at the
    unifier and the comparison holds under the hypotheses
    ([glue_inj_unifier], by CtxConv.v's [ty_eq_unifier_le]). Parts
    (e3d3d3b1) to (e3d3d3b3) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's Injectivity.v
    (CartesianCircle), its [glue_eq], and HypInversion.v, its
    [glue_inv_prime], which gives [glue_eq] under prime hypotheses,
    both proved there by inversion of type equality, and C4's
    Injectivity.v's [pi_inj].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Import CtxConv Presupposition Soundness NfOfUnique GluingPartsGlue GluingGlueGenv GluingFundamental NbeSemComplete.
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

(** * Under hypotheses with a unifier *)

Theorem glue_inj_unifier phi theta Gamma c T f B c' T' f' B' :
  entails_unifier phi theta -> Instances.sat theta phi -> ~ entails phi c -> ~ entails phi c' ->
  ty_eq phi Gamma (TGlue c T f B) (TGlue c' T' f' B') ->
  entails (c :: phi) c' /\ entails (c' :: phi) c /\ ty_eq phi Gamma B B' /\ ty_eq (c :: phi) Gamma T T' /\
  ty_eq (c :: phi) Gamma (equiv T B) (equiv T' B') /\ tm_eq (c :: phi) Gamma f f' (equiv T B).
Proof.
  intros Hth Hs Nc Nc' E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  assert (Off : forall a, ~ entails phi a -> ~ entails [] (csubst theta a)).
  { intros a Na H; apply Na, (entails_csubst_back _ theta _ Hth), (entails_weaken _ _ H); intros x []. }
  pose proof (ty_eq_inst _ _ _ _ _ E Hs) as Ei; cbn [ty_dsubst] in Ei.
  destruct (glue_inj _ _ _ _ _ _ _ _ _ (Off _ Nc) (Off _ Nc') Ei) as (H1 & H2 & EB & ET & _ & Ef).
  apply (entails_csubst_hyp _ _ _ _ Hth) in H1; apply (entails_csubst_hyp _ _ _ _ Hth) in H2.
  destruct (wf_glue_inv _ _ _ _ _ _ HP) as (HB & HT & Hf), (wf_glue_inv _ _ _ _ _ _ HP') as (HB' & HT' & Hf').
  assert (Hle : cof_le (c :: phi) (c' :: phi))
    by (intros x [<- | Hx]; [exact H1 | exact (Entailment.E_hyp _ _ (in_cons _ _ _ Hx))]).
  assert (Hc : cof_le (c :: phi) [csubst theta c])
    by (intros x [<- | []]; exact (proj1 (entails_csubst_conv _ _ c Hth))).
  pose proof (unifier_cons _ _ c Hth) as Hth'.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HGc.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT' _ Hle) as HTc'.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf' _ Hle) as Hfc'.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB _ (cof_le_tl phi c)) as HBc.
  assert (EB' : ty_eq phi Gamma B B').
  { refine (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HB Hth) (TE_trans _ _ _ _ _ _ _)).
    - exact (ty_eq_unifier _ _ _ _ _ Hth (wf_ty_wf_ctx _ _ _ HB) EB).
    - exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HB' Hth)). }
  assert (ET' : ty_eq (c :: phi) Gamma T T').
  { refine (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HT Hth') (TE_trans _ _ _ _ _ _ _)).
    - exact (ty_eq_unifier_le _ _ _ _ _ _ Hth' HGc Hc ET).
    - exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HTc' Hth')). }
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB' _ (cof_le_tl phi c)) as EBc.
  pose proof (equiv_eq _ _ _ _ _ _ HT HBc ET' EBc) as EE.
  repeat split; try assumption.
  rewrite <- ty_dsubst_equiv in Ef.
  pose proof (tm_eq_unifier_le _ _ _ _ _ _ _ Hth' HGc Hc Ef) as Efc.
  apply (E_trans _ _ _ (tm_dsubst theta f)); [exact (tm_eq_dsubst_conv _ _ _ _ _ Hf Hth') |].
  apply (E_trans _ _ _ (tm_dsubst theta f')).
  - exact (E_conv _ _ _ _ _ _ Efc (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hf) Hth'))).
  - exact (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hfc' Hth') (TE_sym _ _ _ _ EE))).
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

(** Under the hypothesis [j = 1], whose unifier sends [j] to [1], they
    are equal only at bases equal under it. *)
Example glue_base_inj_cof f f' B B' :
  ty_eq [ceq (dvar 1) d1] [] (TGlue (ceq (dvar 0) d0) TBool f B) (TGlue (ceq (dvar 0) d0) TBool f' B') ->
  ty_eq [ceq (dvar 1) d1] [] B B'.
Proof.
  set (theta := fun k => match k with 1 => d1 | _ => dvar k end).
  assert (Hth : entails_unifier [ceq (dvar 1) d1] theta)
    by (intros [| [| k]]; [apply Entailment.E_refl | apply Entailment.E_hyp; now left | apply Entailment.E_refl]).
  assert (Hs : Instances.sat theta [ceq (dvar 1) d1]) by (intros c [<- | []]; apply decide_sound; reflexivity).
  assert (N : ~ entails [ceq (dvar 1) d1] (ceq (dvar 0) d0)) by (intros H; discriminate (decide_complete _ _ H)).
  intros E; exact (proj1 (proj2 (proj2 (glue_inj_unifier _ _ _ _ _ _ _ _ _ _ _ Hth Hs N N E)))).
Qed.
