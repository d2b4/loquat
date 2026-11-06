(** The semantic rule of C4's code of a Glue type. Where its cofibration holds
    the code equals its part, whose judgment gives it; off it the code decodes to
    the Glue type of its parts' decodings, and reads back as the code of the
    systems of its part and of its equivalence at the cofibration's faces and of
    its base's readback. Part (n4d8d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemCodesGlue.v, the same rule in the
    completeness model. C4-SNe has no Glue types, and C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingUniv, CartesianUniverses.GluingGlueRules,
    CartesianUniverses.CofStability, CartesianUniverses.ContextLaws,
    CartesianUniverses.GluingConv, CartesianUniverses.GluingEnvExtend,
    CartesianUniverses.GluingEnvModel, CartesianUniverses.GluingLevels,
    CartesianUniverses.GluingPartsGlue,
    CartesianUniverses.NbeGlueReadings, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeRbGlue, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeSemCodesGlue, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeUrbCodes, CartesianUniverses.Presupposition,
    CartesianInterval.Decision, CartesianInterval.Entailment,
    CartesianInterval.Faces, CartesianInterval.FacesCanon,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon.
From Loquat.CartesianInterval Require Entailment Stages.
From Loquat.CartesianUniverses Require Export GluingUniv GluingGlueRules.
From Loquat.CartesianUniverses Require Import CofStability ContextLaws GluingConv GluingEnvExtend GluingEnvModel GluingLevels
  GluingPartsGlue NbeGlueReadings NbePerLaws NbeRbGlue NbeRegular NbeSemCodesGlue NbeShiftLaws NbeUrbCodes
  Presupposition.
Import ListNotations.

(** The universe's clause at any level above it. *)
Lemma guniv_tm_lvl j k k' rho delta Gamma T u c : j < k -> j < k' ->
  guniv_tm (gels k) j rho delta Gamma T u c -> guniv_tm (gels k') j rho delta Gamma T u c.
Proof.
  intros Hk Hk' (B & R & K & N); split; [exact B | split; [exact R | split; [| exact N]]].
  intros A' d' H; apply gels_lt; [exact Hk' |]; exact (proj1 (gels_lt _ _ Hk _ _ _ _ _) (K _ _ H)).
Qed.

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

(** * Off the cofibration *)

(** The code reads back as a normal form of its instance. *)
Lemma gcode_glue_read phi Gamma l c t f b Delta tau rho delta :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  gsem_tm phi Gamma b (TU l) -> gsem_tm (c :: phi) Gamma t (TU l) ->
  gsem_tm (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  genv phi Gamma Delta tau rho delta -> decide [] (csubst delta c) = false ->
  forall m n, readback m (TU l) (cat rho m) delta (ceval (cglue c t f b) rho delta m) = Some n ->
  nf_of Delta (TU l) (tm_subst tau (tm_dsubst delta (cglue c t f b))) n.
Proof.
  intros Hb Ht Hf Gb Gt Gf Hg Hd m n Hn; pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (W_glue _ _ _ _ _ _ (W_El _ _ _ _ Hb) (W_El _ _ _ _ Ht) Hf) as WG.
  destruct (gglue_setup _ _ _ _ _ _ WG (gsem_W_El _ _ _ _ Hb Gb) (gsem_W_El _ _ _ _ Ht Gt) Gf) as (Tf & WF & IF & k & Hl).
  destruct (Hl k (Nat.le_refl k)) as (Ib & It & Ie).
  destruct (gglue_at_clause _ _ _ _ _ _ _ Tf WF It Ie IF _ _ _ _ Hg (Ib _ _ _ _ Hg)) as (_ & _ & _ & (Ha1 & Ha2 & _ & Pt) & _).
  pose proof (cereg_shift dvar _ Gr) as G1.
  pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Es.
  pose proof (dcomp_id_l delta) as Qd.
  pose proof (Stages.csubst_seq _ _ c Qd) as E0.
  assert (Hc : forall e, In e (faces (csubst delta c)) -> decide [] (csubst (dcomp (face_mgu e) delta) c) = true)
    by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
  pose proof (fun e => ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift (face_mgu e) _ _ Es)) as Ee.
  assert (Qe : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) (dcomp dvar delta)))
    by (intros e i; exact (f_equal (dsubst (face_mgu e)) (eq_sym (Qd i)))).
  (* The part at the faces. *)
  assert (Ft : forall e, In e (faces (csubst delta c)) -> exists x,
      urb l (ceval t (cenv_shift (face_mgu e) (cenv_shift dvar rho)) (dcomp (face_mgu e) (dcomp dvar delta))) x /\
      nf_of (dctx (face_mgu e) Delta) (TU l) (tm_dsubst (face_mgu e) (tm_subst tau (tm_dsubst delta t))) x).
  { intros e He; pose proof (genv_cof c _ _ _ _ _ _ (genv_stage (face_mgu e) _ _ _ _ _ _ Hg)) as Hge.
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ht Gt (Hge (Hc e He))) as (x & U & N).
    rewrite <- tm_later, tm_ren_id in N; exists x; split; [| exact N].
    refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ G1))) _ U).
    exact (comp_eq_eval _ _ _ _ _ (Ee e) (Qe e)). }
  destruct (crbcodes_agree l t _ (dcomp dvar delta) t _ (dcomp dvar delta) (faces (csubst delta c)) G1 G1) as (S' & HS & _).
  { intros e He; destruct (Ft e He) as (x & U & _); exact (ex_intro _ x (conj U U)). }
  (* The equivalence at the faces. *)
  assert (Fe : forall e, In e (faces (csubst delta c)) ->
      gequiv_nf (TEl t) f (TEl b) (cenv_shift (face_mgu e) (cenv_shift dvar rho)) (dcomp (face_mgu e) (dcomp dvar delta))
        (dctx (face_mgu e) Delta) (ty_dsubst (face_mgu e) (equiv (TEl (tm_subst tau (tm_dsubst delta t))) (TEl (tm_subst tau (tm_dsubst delta b)))))
        (tm_dsubst (face_mgu e) (tm_subst tau (tm_dsubst delta f)))).
  { intros e He; destruct (Pt _ (Hc e He)) as (_ & _ & _ & Pn).
    exact (gequiv_nf_eenv _ _ _ _ _ _ _ _ _ _ (ceenv_shift (face_mgu e) _ _ Es) (Qe e) Pn). }
  destruct (crbeqv_agree (TEl t) (TEl b) f _ (dcomp dvar delta) (TEl t) (TEl b) f _ (dcomp dvar delta) (faces (csubst delta c)) G1 G1) as (s & Hq & _).
  { intros e He; destruct (Fe e He) as (x & C & _); exact (ex_intro _ x (conj C C)). }
  (* The base, and the code's reading. *)
  destruct (gsem_univ_read _ _ _ _ _ _ _ _ Hb Gb Hg) as (tb & Ub & Nb).
  pose proof (urb_eq _ _ _ _ (proj1 (creg_eval b _ (dcomp dvar delta) G1)) (comp_eq_eval _ _ _ _ _ Es (seq_sym _ _ Qd)) Ub) as Ub1.
  assert (U1 : urb l (ceval (cglue c t f b) rho delta) (cglue (ccanon (csubst delta c)) S' s tb)).
  { rewrite <- E0; apply urb_cglue_off; [exact Gr | rewrite E0; exact Hd | rewrite E0; exact HS | rewrite E0; exact Hq | exact Ub1]. }
  assert (Hu : urb l (ceval (cglue c t f b) rho delta) n).
  { exists m; rewrite (readback_univ_any m l (fun _ => vbot) dvar (cat rho m) delta); exact Hn. }
  rewrite (urb_unique _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hu U1).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (T_cglue _ _ _ _ _ _ _ Hb Ht Hf)) as Ti.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Ti |- *.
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

(** * The rule *)

Theorem gsem_T_cglue phi Gamma l c t f b :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  gsem_tm phi Gamma b (TU l) -> gsem_tm (c :: phi) Gamma t (TU l) ->
  gsem_tm (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  gsem_tm phi Gamma (cglue c t f b) (TU l).
Proof.
  intros Hb Ht Hf Gb Gt Gf; pose proof (T_cglue _ _ _ _ _ _ _ Hb Ht Hf) as Tc.
  apply (gsem_tm_intro _ _ _ _ (S l)); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tc) as Ti; cbn [ty_dsubst ty_subst] in Ti.
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] |].
  cbn [ty_dsubst ty_subst].
  pose proof (creg_eval (cglue c t f b) _ delta Gr) as Rc.
  destruct (decide [] (csubst delta c)) eqn:Hd.
  - (* On the cofibration, the code is its part. *)
    pose proof (genv_cof _ _ _ _ _ _ _ Hg Hd) as Hc.
    pose proof (E_sym _ _ _ _ _ (E_cglue_face _ _ _ _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hb) (has_ty_cof_weaken _ c _ _ _ Ht)
      (has_ty_cof_weaken _ c _ _ _ Hf) (Entailment.entails_head _ _))) as Eq.
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_U _ _ _) Gt _ _ _ _ Hc) as (k & G).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (W_U (c :: phi) Gamma l (wf_ctx_cof_weaken _ c _ (has_ty_wf_ctx _ _ _ _ Hb)))) Hc) as (k' & C).
    pose proof (genv_tm_eq _ _ _ _ _ _ Hc _ _ _ Eq) as Es; cbn [ty_dsubst ty_subst] in Es.
    pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr
      (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ Eq Hc) G)
      (tm_eq_ty_refl _ _ _ _ Es) Es) as G'.
    destruct (gl_univ _ _ _ _ _ _ _ _ Gr Rc G') as (Hj & Hu).
    exact (guniv_tm_lvl _ _ _ _ _ _ _ _ _ Hj (Nat.lt_succ_diag_r l) Hu).
  - (* Off it, the code is the Glue type's. *)
    pose proof (Stages.csubst_seq _ _ c (dcomp_id_l delta)) as E0.
    rewrite <- E0 in Hd.
    pose proof (W_glue _ _ _ _ _ _ (W_El _ _ _ _ Hb) (W_El _ _ _ _ Ht) Hf) as WG.
    destruct (gsem_W_glue _ _ _ _ _ _ WG (gsem_W_El _ _ _ _ Hb Gb) (gsem_W_El _ _ _ _ Ht Gt) Gf) as (k & IA).
    pose proof (genv_ty_eq _ _ _ _ _ _ Hg _ _ (TE_sym _ _ _ _ (TE_El_glue _ _ _ _ _ _ _ Tc))) as Ei; cbn [ty_dsubst ty_subst] in Ei.
    rewrite E0 in Hd.
    refine (gcode_univ_at _ k _ _ _ _ _ _ Gr (conj Rc (conj Ti (tyof_U_self _ _ _ _ HD)))
      (genv_tm_cper _ _ _ _ _ _ _ _ Tc Hg) _ _ _ (gty_conv _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hg) Ei)
      (gcode_glue_read _ _ _ _ _ _ _ _ _ _ _ Hb Ht Hf Gb Gt Gf Hg Hd)).
    + apply (ccode_cglue_off _ _ _ _ _ _); rewrite E0; exact Hd.
    + intros A1 d1; apply (ccode_cglue_off_eq _ _ _ _ _ _); rewrite E0; exact Hd.
    + apply (cenv_cof_cglue_off _ _ _ _ _ _ Gr); rewrite E0; exact Hd.
Qed.

(** * Examples *)

(** A code of a Glue type at the false cofibration is glued, its part and
    equivalence reached by no substitution. *)
Example gsem_T_cglue_bot t f : has_ty [ceq d0 d1] [] t (TU 0) ->
  has_ty [ceq d0 d1] [] f (equiv (TEl t) (TEl (cbool 0))) ->
  gsem_tm [] [] (cglue (ceq d0 d1) t f (cbool 0)) (TU 0).
Proof.
  intros Ht Tf.
  assert (No : forall Delta tau rho delta, ~ genv [ceq d0 d1] [] Delta tau rho delta).
  { intros Delta tau rho delta (Hs & _).
    pose proof (entails_nil_eq _ _ (Hs _ (or_introl eq_refl))) as E; discriminate E. }
  apply (gsem_T_cglue _ _ _ _ _ _ _ (T_cbool _ _ _ (C_nil _)) Ht Tf (gsem_T_cbool _ _ _ (C_nil _)));
    intros Delta tau rho delta Hg; destruct (No _ _ _ _ Hg).
Qed.
