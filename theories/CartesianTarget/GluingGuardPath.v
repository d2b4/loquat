(** Path types in the guarded gluing judgments of C5 (GluingGuard.v):
    formation, abstraction over a dimension and application to a
    dimension, as GluingPathRules.v has them over every glued
    substitution, at the parts of GluingGuardPathParts.v. What the
    model gives comes from the completeness model's guarded judgments
    (NbeSemGuardPath.v); what the terms ask of their instances, an
    abstraction's ends equal to its endpoints, is asked at every guarded
    glued substitution ([ggtm_eq]), and an abstraction's body is typed
    under the binder by its own guarded judgment. Part (n5d5e4c3b) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingPathRules.v, restated
    over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingGuardPathParts.
From Loquat.CartesianTarget Require Import GluingTeq NbePlam NbePathEnds Presupposition GluingReflect.
Import ListNotations.

(** * Formation *)

Theorem ggsem_W_path phi Gamma P a k A a0 a1 :
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TPath A a0 a1)) (ty_dsubst zeta (TPath A a0 a1))) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  (forall b, cgv_eq phi Gamma P a k (tend b a0 a1) (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  (forall b, ggsem_tm phi Gamma P a k (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  ggsem_ty phi Gamma P a k (TPath A a0 a1).
Proof.
  intros HPz IA Ve Ie.
  pose proof (cgsem_ty_dc_at _ _ _ _ _ _ HPz) as HP.
  destruct (ggpath_at_intro _ _ _ _ _ _ _ _ HPz IA Ve) as (l & H).
  { intros b Delta tau rho delta Hg.
    pose proof (ggl_line_of _ _ _ _ _ _ _ _ _ _ _ _ _ (dend b) HP IA (cgv_at _ _ _ _ _ _ _ _ (Ve b)) (Ie b) Hg) as G.
    replace (dsubst delta (dend b)) with (dend b) in G by (destruct b; reflexivity).
    exact G. }
  apply (ggsem_ty_intro _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & Hp & Hy & _).
  eexists; eexists; split; [exact (glu_path _ _ _ _ _ _ _ _ _ _ _ TA (gty_same_refl _) (gtm_same_refl _)) |].
  split; [exact Hy |].
  destruct Hy as (N & _ & Nf & _).
  do 3 eexists; split; [exact (TE_refl _ _ _ (nfty_of_wf _ _ _ Nf)) | exact Hp].
Qed.

(** * Abstraction *)

(** An endpoint equal to the body's instance is glued at the line. *)
Lemma ggl_line_eq phi Gamma P a k Delta tau rho delta A t u r :
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t t A ->
  cgsem_tm_eq phi Gamma P a k (tm_dsubst1 r t) u (ty_dsubst1 r A) ->
  ggtm_eq phi Gamma P a k (tm_dsubst1 r t) u (ty_dsubst1 r A) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t A ->
  ggenv phi Gamma P a k Delta tau rho delta ->
  exists l, gl l A rho (dscons (dsubst delta r) delta) Delta (ty_subst tau (ty_dsubst (dscons (dsubst delta r) delta) A))
    (tm_subst tau (tm_dsubst delta u)) (ceval u rho delta).
Proof.
  intros Ct Q Eq IA It Hg; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  pose proof (ggenv_line (dsubst delta r) _ _ _ _ _ _ _ _ _ Hg) as Hl.
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (proj1 Ct) Hl) as (k' & C).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IA It _ _ _ _ Hl) as (l & G).
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ Gr) (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Q Hg)) as P1.
  pose proof (proj1 (cper_l_dsubst _ _ _ _ _ _ _ _ _ Gr Gr (creg_eval u _ delta Gr) (seq_sym _ _ (seq_dsubst1 delta r))) P1) as P'.
  pose proof (Eq _ _ _ _ Hg) as Es.
  rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, tm_line_inst, ty_dsubst_dsubst1, ty_subst_dsubst1, ty_line_inst in Es.
  exists (max l k').
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C P' G) (tm_eq_ty_refl _ _ _ _ Es) Es).
Qed.

Theorem ggsem_T_plam phi Gamma P a k A t a0 a1 :
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TPath A a0 a1)) (ty_dsubst zeta (TPath A a0 a1))) ->
  (forall b, cgv_eq phi Gamma P a k (tend b a0 a1) (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t t A ->
  (forall b, cgsem_tm_eq phi Gamma P a k (tm_dsubst1 (dend b) t) (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  (forall b, ggtm_eq phi Gamma P a k (tm_dsubst1 (dend b) t) (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t A ->
  ggsem_tm phi Gamma P a k (plam t) (TPath A a0 a1).
Proof.
  intros HPz Ve Ct Q Eq IA It.
  destruct (ggpath_at_intro _ _ _ _ _ _ _ _ HPz IA Ve) as (l & H).
  { intros b Delta tau rho delta Hg.
    pose proof (ggl_line_eq _ _ _ _ _ _ _ _ _ _ _ _ (dend b) Ct (Q b) (Eq b) IA It Hg) as G.
    replace (dsubst delta (dend b)) with (dend b) in G by (destruct b; reflexivity).
    exact G. }
  apply (ggsem_tm_intro _ _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & Hp & Hy & _).
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  (* The abstraction's instance, typed from its body's and its ends'. *)
  pose proof (ggsem_line_has_ty _ _ _ _ _ _ _ _ _ _ _ IA It Hg) as Hb.
  assert (Ee : forall b, tm_eq [] Delta (tm_dsubst1 (dend b) (tm_subst (dlift tau) (tm_dsubst (dup delta) t)))
      (tm_subst tau (tm_dsubst delta (tend b a0 a1)))
      (ty_dsubst1 (dend b) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))).
  { intros b; pose proof (Eq b _ _ _ _ Hg) as Es.
    rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, ty_dsubst_dsubst1, ty_subst_dsubst1 in Es.
    replace (dsubst delta (dend b)) with (dend b) in Es by (destruct b; reflexivity).
    exact Es. }
  pose proof (T_plam [] Delta _ _ _ _ (has_ty_wf_ty _ _ _ _ Hb) Hb (Ee false) (Ee true)) as Tl.
  pose proof (has_ty_wf_ty _ _ _ _ Tl) as HT'.
  eexists; eexists; split; [exact (glu_path _ _ _ _ _ _ _ _ _ _ _ TA (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hy |- *.
  split; [exact (Logic.conj (creg_eval _ _ _ Gr) (Logic.conj Tl Hy)) |].
  do 3 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hp |]].
  (* The body, along β, at each dimension. *)
  intros r.
  pose proof (ggenv_line r _ _ _ _ _ _ _ _ _ Hg) as Hl.
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IA It _ _ _ _ Hl) as (l1 & Gt).
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (proj1 Ct) Hl) as (k' & C).
  pose proof (creg_papp _ r (creg_eval (plam t) _ delta Gr)) as Rc.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gr Rc (ccof_sym _ _ (ccof_papp_plam t rho delta r Gr))
    (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Ct Hl)) as P1.
  pose proof (cereg_shift dvar _ Gr) as G1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))
    (dscons_seq r _ _ (seq_sym _ _ (dcomp_id_l delta))) Rc (comp_eq_refl _) (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C P1 Gt)) as G.
  pose proof (E_path_beta _ _ _ _ _ _ r Tl Hb) as Ebeta.
  rewrite tm_line_inst, ty_line_inst in Ebeta.
  rewrite ty_line_inst.
  exact (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 Rc (TA dvar r)
    (gl_conv _ _ _ _ _ _ _ _ _ _ G1 G (tm_eq_ty_refl _ _ _ _ Ebeta) (E_sym _ _ _ _ _ Ebeta))).
Qed.

(** * Application *)

Theorem ggsem_T_papp phi Gamma P a k A a0 a1 t r :
  cgsem_tm_eq phi Gamma P a k t t (TPath A a0 a1) -> ggsem_tm phi Gamma P a k t (TPath A a0 a1) ->
  ggsem_tm phi Gamma P a k (papp t r) (ty_dsubst1 r A).
Proof.
  intros Ct It Delta tau rho delta Hg.
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (It _ _ _ _ Hg) as (l1 & X & Gt); cbn [tm_dsubst tm_subst].
  pose proof (creg_eval t _ delta Gr) as Rt.
  (* The parts that the path's clause names. *)
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (proj1 Ct) Hg) as (k' & (R & D)).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D0) as (PA & EA & DA & _ & SE).
  destruct (proj1 (SE _ _ _ _) (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr Rt D0 Gt)) as (_ & T1 & t0 & t1 & _ & Hp & _).
  pose proof (gl_papp (max k' l1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar (dsubst delta r) Gr Rt
    (fun s r0 => glu_cumu k' _ _ _ _ _ _ (Nat.le_max_l k' l1) (DA s r0)) Hp
    (gl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_r k' l1) Gt)) as G0.
  rewrite dctx_id, tm_dsubst_id in G0.
  (* Along the model, to the instance's closure. *)
  pose proof (creg_papp _ (dsubst delta r) Rt) as Rp.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ Gr) Gr (ceenv_shift_dvar _ Gr)
    (dscons_seq _ _ _ (dcomp_id_l delta)) Rp (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rt)) G0) as G1.
  destruct (ggenv_line_cteq _ _ _ _ _ _ _ _ _ _ _ _ r (proj1 Ct) Hg) as (k2 & C).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr Rp (ccof_eval_papp t r rho delta Gr)
    (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ (cgsem_papp _ _ _ _ _ _ _ _ _ _ r r Ct (E_refl _ _)) Hg)) as Pc.
  eexists; eexists; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pc G1).
Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, the constant path at
    [true] applied at an end is judged. *)
Example ggsem_papp_plam_true : ggsem_tm [] [] TBool ctop ttrue (papp (plam ttrue) d0) TBool.
Proof.
  pose proof (W_bool (cshift_ctx []) (dshift_ctx [TBool]) (C_cons _ _ _ (C_nil _) (W_bool _ _ (C_nil _)))) as HB.
  pose proof (T_true (cshift_ctx []) (dshift_ctx [TBool]) (C_cons _ _ _ (C_nil _) (W_bool _ _ (C_nil _)))) as Tt.
  pose proof (Typing.E_refl [] [TBool] ttrue TBool (T_true _ _ (C_cons _ _ _ (C_nil _) (W_bool _ _ (C_nil _))))) as Et.
  pose proof (gsem_T_plam [] [TBool] TBool ttrue ttrue ttrue HB Tt Et Et (gsem_W_bool _ _) (gsem_T_true _ _)) as Hp.
  exact (ggsem_T_papp [] [] TBool ctop ttrue TBool ttrue ttrue (plam ttrue) d0 cgsem_plam_true
    (ggsem_tm_of _ _ _ _ _ _ _ Hp)).
Qed.
