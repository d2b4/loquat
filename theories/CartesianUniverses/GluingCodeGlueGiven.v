(** A code of a Glue type at one closure in C4's gluing family, off its cofibration: given its parts'
    readings where the cofibration holds and its base's, and the Glue type's parts at the closure's later
    stages ([gglue_given], GluingGlueAt.v), the code reads back as a normal form of its instance
    ([gcode_glue_read]), and is glued at the universe ([gcode_glue_given]), its decoding being the Glue type
    GluingGlueClosure.v's [gty_glue_given] glues. Part (n4e6d2) of C4's Norm (docs/plans/c4-norm.md), for a
    composition in a universe, whose code is known at one closure and not at a rule's instance.

    Source: Written here, following C4's NbeSemCodesGlue.v, the same rule in the completeness model. C4-SNe
    has no Glue types, and C3 (CartesianCircle) has no universes. GluingCodeGlue.v's [gsem_T_cglue] reads
    it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon.
From Loquat.CartesianInterval Require Entailment Stages.
From Loquat.CartesianUniverses Require Export GluingUniv GluingGlueClosure.
From Loquat.CartesianUniverses Require Import GluingConv GluingPartsGlue NbeGlueReadings NbePerLaws NbeRbGlue NbeSemCodesGlue NbeUrbCodes Presupposition.
Import ListNotations.

(** A code's reading at a closure, and that it is a normal form of its instance. *)
Definition gcode_nf l t rho delta Gamma u : Prop :=
  exists n, urb l (ceval t rho delta) n /\ nf_of Gamma (TU l) u n.

(** A decoding's code read back at a face is a reading of the term there. *)
Lemma urb_of_code_el l t rho sigma delta m u : cereg rho ->
  readback_code m l (TEl t) (venv sigma (cat rho (S m))) delta = Some u ->
  urb l (ceval t (cenv_shift sigma rho) delta) u.
Proof.
  intros G H; destruct m as [| m]; [discriminate |]; cbn [readback_code] in H.
  rewrite (readback_univ_any m l _ _ (fun _ => vbot) dvar) in H.
  exists (S (S m)).
  refine (readback_le m (S (S m)) (TU l) _ _ _ _ _ _ u ltac:(lia) (env_le_refl _) (seq_refl _) _ H).
  intros s; apply eval_le; [lia | apply env_le_refl].
Qed.

Section Closure.
Variables (l j : nat) (c : cof) (t f b : tm) (rho : cenv) (delta : stage) (Delta : list ty) (t' f' b' : tm).
Hypotheses (Gr : cereg rho) (Ti : has_ty [] Delta (cglue (csubst delta c) t' f' b') (TU l))
  (Hv : gglue_given j c (TEl t) f (TEl b) rho delta Delta (TEl t') f' (TEl b'))
  (Rb : gcode_nf l b rho delta Delta b')
  (Rt : forall s, decide [] (csubst (dcomp s delta) c) = true ->
    gcode_nf l t (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (tm_dsubst s t'))
  (Hd : decide [] (csubst delta c) = false).

(** The code reads back as a normal form of its instance. *)
Lemma gcode_glue_read : forall m n, readback m (TU l) (cat rho m) delta (ceval (cglue c t f b) rho delta m) = Some n ->
  nf_of Delta (TU l) (cglue (csubst delta c) t' f' b') n.
Proof.
  intros m n Hn.
  pose proof (cereg_shift dvar _ Gr) as G1.
  pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Es.
  pose proof (dcomp_id_l delta) as Qd.
  pose proof (Stages.csubst_seq _ _ c Qd) as E0.
  assert (Hc : forall e, In e (faces (csubst delta c)) -> decide [] (csubst (dcomp (face_mgu e) delta) c) = true)
    by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
  pose proof (fun e => ceenv_shift (face_mgu e) _ _ Es) as Ee.
  assert (Qe : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) (dcomp dvar delta)))
    by (intros e i; exact (f_equal (dsubst (face_mgu e)) (eq_sym (Qd i)))).
  (* The part at the faces. *)
  assert (Ft : forall e, In e (faces (csubst delta c)) -> exists x,
      urb l (ceval t (cenv_shift (face_mgu e) (cenv_shift dvar rho)) (dcomp (face_mgu e) (dcomp dvar delta))) x /\
      nf_of (dctx (face_mgu e) Delta) (TU l) (tm_dsubst (face_mgu e) t') x).
  { intros e He; destruct (Rt _ (Hc e He)) as (x & U & N); exists x; split; [| exact N].
    refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ G1))) _ U).
    exact (comp_eq_eval _ _ _ _ _ (Ee e) (Qe e)). }
  destruct (crbcodes_agree l t _ (dcomp dvar delta) t _ (dcomp dvar delta) (faces (csubst delta c)) G1 G1) as (S' & HS & _).
  { intros e He; destruct (Ft e He) as (x & U & _); exact (ex_intro _ x (conj U U)). }
  (* The equivalence at the faces. *)
  assert (Fe : forall e, In e (faces (csubst delta c)) ->
      gequiv_nf (TEl t) f (TEl b) (cenv_shift (face_mgu e) (cenv_shift dvar rho)) (dcomp (face_mgu e) (dcomp dvar delta))
        (dctx (face_mgu e) Delta) (ty_dsubst (face_mgu e) (equiv (TEl t') (TEl b'))) (tm_dsubst (face_mgu e) f')).
  { intros e He; destruct (gglue_on_fun _ _ _ _ _ _ _ _ _ _ _ Gr Hv _ (Hc e He)) as (_ & _ & Pn).
    exact (gequiv_nf_eenv _ _ _ _ _ _ _ _ _ _ (Ee e) (Qe e) Pn). }
  destruct (crbeqv_agree (TEl t) (TEl b) f _ (dcomp dvar delta) (TEl t) (TEl b) f _ (dcomp dvar delta) (faces (csubst delta c)) G1 G1) as (s & Hq & _).
  { intros e He; destruct (Fe e He) as (x & C & _); exact (ex_intro _ x (conj C C)). }
  (* The base, and the code's reading. *)
  destruct Rb as (tb & Ub & Nb).
  pose proof (urb_shift_dvar _ _ _ _ _ Gr Ub) as Ub1.
  assert (U1 : urb l (ceval (cglue c t f b) rho delta) (cglue (ccanon (csubst delta c)) S' s tb)).
  { rewrite <- E0; apply urb_cglue_off; [exact Gr | rewrite E0; exact Hd | rewrite E0; exact HS | rewrite E0; exact Hq | exact Ub1]. }
  rewrite (urb_read_eq _ _ _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hn U1).
  destruct (ccanon_entails _ _ (Entailment.entails_head _ _) (Entailment.entails_head _ _) Hd) as [H1 H2].
  apply (nf_cglue _ _ _ _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Ti)); [| exact H1 | exact H2 | | | exact Nb].
  - intros H; pose proof (decide_complete _ _ H) as Hx; rewrite Hx in Hd; discriminate.
  - destruct HS as (m1 & H1').
    refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ (H1' m1 (S m1) (Nat.le_refl _) (Nat.le_succ_diag_r _))).
    intros e x He Ex; destruct (Ft e He) as (x' & U' & N').
    rewrite (urb_unique _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ (cereg_shift _ _ G1))) (urb_of_code_el _ _ _ _ _ _ _ G1 Ex) U').
    exact N'.
  - destruct Hq as (m1 & H1').
    refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ (H1' m1 (S m1) (Nat.le_refl _) (Nat.le_succ_diag_r _))).
    intros e x He Ex.
    exact (gequiv_nf_read _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (Fe e He) (crb_venv_eval _ _ _ _ _ _ _ Ex)).
Qed.

(** The code is glued at the universe, its decoding being the Glue type glued at the closure. *)
Theorem gcode_glue_given : cper (TU l) rho delta (ceval (cglue c t f b) rho delta) (ceval (cglue c t f b) rho delta) ->
  gty j (TEl b) rho delta Delta (TEl b') ->
  gty_rel Delta (TGlue (csubst delta c) (TEl t') f' (TEl b')) (TGlue c (TEl t) f (TEl b)) rho delta ->
  guniv_tm (gels (S l)) l rho delta Delta (TU l) (cglue (csubst delta c) t' f' b') (ceval (cglue c t f b) rho delta).
Proof.
  intros Pc Ib HR.
  pose proof (TE_El_glue _ _ _ _ _ _ _ Ti) as Eg.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ Eg)) as WG.
  pose proof (Stages.csubst_seq _ _ c (dcomp_id_l delta)) as E0.
  refine (gcode_univ_at _ j _ _ _ _ _ _ Gr (conj (creg_eval _ _ _ Gr) (conj Ti (tyof_U_self _ _ _ _ (has_ty_wf_ctx _ _ _ _ Ti))))
    Pc _ _ _ (gty_conv _ _ _ _ _ _ _ Gr (gty_glue_given _ _ _ _ _ _ _ _ _ _ _ Gr Hv Ib WG HR) (TE_sym _ _ _ _ Eg))
    gcode_glue_read).
  + apply (ccode_cglue_off _ _ _ _ _ _); rewrite E0; exact Hd.
  + intros A1 d1; apply (ccode_cglue_off_eq _ _ _ _ _ _); rewrite E0; exact Hd.
  + apply (cenv_cof_cglue_off _ _ _ _ _ _ Gr); rewrite E0; exact Hd.
Qed.

End Closure.

(** * Examples *)

(** The code of the booleans reads as itself at any closure. *)
Example gcode_nf_cbool l rho delta Gamma : wf_ctx [] Gamma -> gcode_nf l (cbool l) rho delta Gamma (cbool l).
Proof.
  intros HG; exists (cbool l); split; [exists 2; reflexivity | apply nf_cbool, Typing.E_refl, T_cbool, HG].
Qed.
