(** Pairs in the guarded gluing judgments of C5 (GluingGuard.v), as
    GluingSigmaRules.v has them over every glued substitution: a
    family's instance at a guarded term, the pair rule, and pairs at the
    singleton type [Σx:A. Id_A(x, a1)], which [scontr_path] builds. The
    Σ type and its family are judged over every glued substitution, as
    in the completeness model's NbeSemGuardSigma.v; the components are
    judged only at the guarded ones, and their instances' typing comes
    from their guarded gluing judgments. Part (n5d5e4c3c) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSigmaRules.v
    ([gsem_T_pair]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuardEnv GluingSigmaRules NbeSemGuardSigma.
From Loquat.CartesianTarget Require Import NbeRenLaws Presupposition SubstOrder GluingReflectSigma
  GluingReflectPath GluingIdRules GluingWeaken.
Import ListNotations.

(** * A family at a guarded term *)

(** The family's closure at a guarded term, consed to the environment,
    is its instance at the term, at one level for every guarded
    substitution. *)
Lemma ggenv_family_at phi Gamma P a k A B u : wf_ty phi (A :: P :: Gamma) B ->
  cgsem_tm_eq phi Gamma P a k u u A ->
  exists l, forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    cteq l B (ccons (ceval u rho delta) rho) delta (ty_subst1 u B) rho delta.
Proof.
  intros WB Cu.
  destruct (csem_motive _ _ _ _ _ (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WB))) as (l & H).
  exists l; intros Delta tau rho delta Hg; pose proof Hg as ((Hs & _ & _ & Gr & Hp & _) & _).
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cu Hg) as Px.
  rewrite <- (ty_subst_id A) in Px.
  pose proof (H _ _ _ _ _ _ u Hs Gr Gr Hp Px) as C.
  rewrite ty_subst_up_var in C; exact C.
Qed.

Theorem ggsem_ty_subst1 phi Gamma P a k A B u :
  wf_ty phi (P :: Gamma) A -> wf_ty phi (A :: P :: Gamma) B ->
  gsem_ty phi (P :: Gamma) A -> gsem_ty phi (A :: P :: Gamma) B ->
  cgv_eq phi Gamma P a k u u A -> ggsem_tm phi Gamma P a k u A ->
  ggsem_ty phi Gamma P a k (ty_subst1 u B).
Proof.
  intros WA WB IA (lB & IB) Hu Iu.
  pose proof (cgv_at _ _ _ _ _ _ _ _ Hu) as Cu.
  destruct (ggenv_family_at _ _ _ _ _ _ _ _ WB Cu) as (l & HC).
  exists (max lB l); intros Delta tau rho delta Hg; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) Iu _ _ _ _ Hg) as (lu & Gu).
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cu Hg) as Px.
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ (proj1 Hg) WA Px (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ Hu Hg) Gu) as Hc.
  pose proof (IB _ _ _ _ Hc) as T.
  pose proof (gty_model _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Px)) Gr) Gr
    (HC _ _ _ _ Hg) T) as M.
  rewrite ty_dsubst_subst1, ty_subst_subst1, ty_subst1_up; exact M.
Qed.

(** * Pairs *)

(** The typing of a pair's components, at a guarded instance. *)
Lemma ggenv_pair_typed phi Gamma P a k Delta tau rho delta A B u v :
  wf_ty phi (P :: Gamma) A -> wf_ty phi (A :: P :: Gamma) B ->
  gsem_ty phi (P :: Gamma) A -> ggsem_ty phi Gamma P a k (ty_subst1 u B) ->
  ggsem_tm phi Gamma P a k u A -> ggsem_tm phi Gamma P a k v (ty_subst1 u B) ->
  ggenv phi Gamma P a k Delta tau rho delta ->
  wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)) /\
  wf_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)) /\
  has_ty [] Delta (tm_subst tau (tm_dsubst delta u)) (ty_subst tau (ty_dsubst delta A)) /\
  has_ty [] Delta (tm_subst tau (tm_dsubst delta v))
    (ty_subst1 (tm_subst tau (tm_dsubst delta u)) (ty_subst (up tau) (ty_dsubst delta B))).
Proof.
  intros WA WB IA IB Iu Iv Hg.
  pose proof (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ (W_sigma _ _ _ _ WA WB)) as HS.
  cbn [ty_dsubst ty_subst] in HS; destruct (wf_sigma_inv _ _ _ _ HS) as (WA0 & WB0).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) Iu _ _ _ _ Hg) as (lu & Gu).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IB Iv _ _ _ _ Hg) as (lv & Gv).
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gv) as Tv0.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Tv0.
  exact (Logic.conj WA0 (Logic.conj WB0 (Logic.conj (gl_typed _ _ _ _ _ _ _ _ Gu) Tv0))).
Qed.

Theorem ggsem_T_pair phi Gamma P a k A B u v :
  wf_ty phi (P :: Gamma) A -> wf_ty phi (A :: P :: Gamma) B ->
  cgsem_tm_eq phi Gamma P a k u u A -> cgsem_tm_eq phi Gamma P a k v v (ty_subst1 u B) ->
  gsem_ty phi (P :: Gamma) A -> gsem_ty phi (A :: P :: Gamma) B -> ggsem_ty phi Gamma P a k (ty_subst1 u B) ->
  ggsem_tm phi Gamma P a k u A -> ggsem_tm phi Gamma P a k v (ty_subst1 u B) ->
  ggsem_tm phi Gamma P a k (pair u v) (TSigma A B).
Proof.
  intros WA WB Cu Cv IA IB IBu Iu Iv.
  pose proof (W_sigma _ _ _ _ WA WB) as HT.
  pose proof (cgsem_pair _ _ _ _ _ _ _ _ _ _ _ (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WA))
    (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WB)) Cu Cv) as Cp.
  destruct (gsigma_at _ _ _ _ HT IA IB) as (l & H).
  apply (ggsem_tm_intro _ _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ (proj1 Hg)) as (TA & TB & Hf & Hy).
  pose proof Hg as ((_ & _ & HD & Gr & _) & _).
  destruct (ggenv_pair_typed _ _ _ _ _ _ _ _ _ _ _ _ _ WA WB IA IBu Iu Iv Hg) as (WA0 & WB0 & Tu0 & Tv0).
  pose proof (T_pair _ _ _ _ _ _ WA0 WB0 Tu0 Tv0) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ HT) as HT'.
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cp Hg) as Pp.
  pose proof (creg_eval (pair u v) _ delta Gr) as Rc.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  eexists; eexists; split; [exact (glu_sigma _ _ _ _ _ _ _ _ _ _ _ _ TA TB (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in HT' |- *.
  split; [exact (Logic.conj Rc (Logic.conj Tl Hy)) |].
  do 2 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hf |]].
  split; [intros xi; exact (proj1 (cper_sigma_ren _ _ _ _ _ xi Gr Pp)) |].
  split.
  - (* The first projection, at the identity. *)
    destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) Iu _ _ _ _ Hg) as (l1 & Gu).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) (proj1 Hg)) as (k1 & C).
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr (creg_fst _ Rc) (ccof_sym _ _ (ccof_fst_pair u v rho delta Gr))
      (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cu Hg)) as Pu.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pu Gu) as M.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr))
      (seq_sym _ _ (dcomp_id_l _)) (creg_fst _ Rc) (comp_eq_refl _) M) as M1.
    refine (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 (creg_fst _ Rc) (TA (fun n => n) dvar)
      (gl_conv _ _ _ _ _ _ _ _ _ _ G1 M1 (TE_refl _ _ _ WA0) _)).
    exact (E_sym _ _ _ _ _ (E_fst_beta _ _ _ _ _ _ WA0 WB0 Tu0 Tv0)).
  - (* The second projection, at a renaming. *)
    intros xi Theta Hxi Wt x Hx Ex Hb Hbt.
    assert (Hxi' : ren_ok xi (dctx dvar Delta) Theta) by (rewrite dctx_id; exact Hxi).
    pose proof (ggenv_later dvar xi _ _ _ _ _ _ _ _ _ _ Hg Hxi' Wt) as Hg'.
    pose proof (ty_later dvar xi tau delta A) as E1; rewrite ty_dsubst_id in E1.
    pose proof (tm_later dvar xi tau delta (pair u v)) as E3; rewrite tm_dsubst_id in E3.
    cbn [tm_dsubst tm_subst] in E3.
    rewrite E1 in Hb, Hbt; rewrite E3 in Hb, Hbt |- *.
    pose proof (genv_cons _ _ _ _ _ _ A _ x l (proj1 Hg') WA Hx Hbt (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr TA Hb)) as Hc.
    destruct IB as (k1 & IB0).
    pose proof (IB0 _ _ _ _ Hc) as Hy1.
    destruct (Iv _ _ _ _ Hg') as (l2 & T0 & Gv).
    pose proof (cereg_ren xi _ (cereg_shift dvar _ Gr)) as Gr'.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    pose proof (cereg_ccons _ _ Rx Gr') as Gc.
    (* The pair's computation, at the renaming. *)
    pose proof (comp_eq_eval_ren (pair u v) xi _ delta Gr) as Ee.
    assert (Cf : ccof x (ceval u (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta))).
    { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_trans _ _ _ Ex (comp_eq_trans _ _ _ (comp_eq_ren_fst _ _) (comp_eq_fst _ _ Ee))))
        (ccof_fst_pair _ _ _ _ Gr')). }
    assert (Cs : ccof (ceval v (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)) (cren xi (csnd (ceval (pair u v) rho delta)))).
    { refine (ccof_sym _ _ (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_trans _ _ _ (comp_eq_ren_snd _ _) (comp_eq_snd _ _ Ee)))
        (ccof_snd_pair _ _ _ _ Gr'))). }
    pose proof (creg_eval u _ (dcomp dvar delta) Gr') as Ru.
    pose proof (creg_ren xi _ (creg_snd _ Rc)) as Rs.
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr' Ru Cf Hx) as Px.
    destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ WB (proj1 Hg') Px) as (k2 & C2).
    pose proof (cteq_sym _ _ _ _ _ _ _ Gc Gr' C2) as Cb.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr' Gc Cb) (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cv Hg')) as Pv.
    pose proof (cper_r_ccof _ _ _ _ _ _ Gc Rs Cs Pv) as Pv'.
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gc Hy1 (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr' Gc Cb Pv' Gv)) as G.
    refine (gl_self _ _ _ _ _ _ _ _ _ _ _ Gc Rs (TB xi dvar x Hx) _).
    pose proof (ty_later_up dvar xi tau delta B (fst (pair (tm_subst (fun n => tm_ren xi (tm_dsubst dvar (tau n))) (tm_dsubst (dcomp dvar delta) u))
      (tm_subst (fun n => tm_ren xi (tm_dsubst dvar (tau n))) (tm_dsubst (dcomp dvar delta) v))))) as E2.
    rewrite ty_dsubst_id in E2; rewrite E2.
    destruct (ggenv_pair_typed _ _ _ _ _ _ _ _ _ _ _ _ _ WA WB IA IBu Iu Iv Hg') as (WA1 & WB1 & Tu1 & Tv1).
    pose proof (E_fst_beta _ _ _ _ _ _ WA1 WB1 Tu1 Tv1) as Ef.
    pose proof (E_snd_beta _ _ _ _ _ _ WA1 WB1 Tu1 Tv1) as Es.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ Wt WB1 Tu1 (E_sym _ _ _ _ _ Ef)) as Ety.
    pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ Es) Ety) as Eb.
    rewrite ty_subst1_up in Eb.
    exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gc G (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eb)))) Eb).
Qed.

(** * The singleton type *)

(** The singleton type's family [Id_A(x, a1)], over [x : A]. *)
Lemma gsem_singleton_fam phi Gamma A a1 : wf_ty phi Gamma (singleton A a1) -> has_ty phi Gamma a1 A ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma a1 A ->
  gsem_ty phi (A :: Gamma) (TId (ty_ren S A) (var 0) (tm_ren S a1)).
Proof.
  intros HS Ta1 IA Ia1; destruct (wf_sigma_inv _ _ _ _ HS) as [WA WF].
  exact (gsem_W_id _ _ _ _ _ WF (gsem_ty_wk _ _ _ _ WA IA) (gsem_var _ _ _ _ (in_here _ _))
    (gsem_tm_wk _ _ _ _ _ Ta1 Ia1)).
Qed.

(** An element of the singleton type from its two components, the
    guarded counterpart of ScontrTyping.v's [has_ty_pair_singleton]. *)
Theorem ggsem_T_pair_singleton phi Gamma P a k A a1 u q :
  wf_ty phi (P :: Gamma) (singleton A a1) -> has_ty phi (P :: Gamma) a1 A ->
  cgsem_tm_eq phi Gamma P a k u u A -> cgsem_tm_eq phi Gamma P a k q q (TId A u a1) ->
  gsem_ty phi (P :: Gamma) A -> gsem_tm phi (P :: Gamma) a1 A -> ggsem_ty phi Gamma P a k (TId A u a1) ->
  ggsem_tm phi Gamma P a k u A -> ggsem_tm phi Gamma P a k q (TId A u a1) ->
  ggsem_tm phi Gamma P a k (pair u q) (singleton A a1).
Proof.
  intros HS Ta1 Cu Cq IA Ia1 IT Iu Iq; destruct (wf_sigma_inv _ _ _ _ HS) as [WA WF].
  unfold singleton; rewrite <- (singleton_fam_subst u A a1) in Cq, IT, Iq.
  exact (ggsem_T_pair _ _ _ _ _ _ _ _ _ WA WF Cu Cq IA (gsem_singleton_fam _ _ _ _ HS Ta1 IA Ia1) IT Iu Iq).
Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, the pair of [true]
    with itself is judged. *)
Example ggsem_pair_true : ggsem_tm [] [] TBool ctop ttrue (pair ttrue ttrue) (TSigma TBool TBool).
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_bool [] [] (C_nil []))) as W1.
  pose proof (W_bool _ _ W1) as HB.
  pose proof (W_bool _ _ (C_cons _ _ _ W1 HB)) as HB1.
  pose proof (cgsem_tm_of [] [] TBool ctop ttrue _ _ _ (csem_true _ _ (csem_ctx_of _ _ W1))) as Ct.
  pose proof (ggsem_tm_of [] [] TBool ctop ttrue _ _ (gsem_T_true _ _)) as It.
  exact (ggsem_T_pair [] [] TBool ctop ttrue TBool TBool ttrue ttrue HB HB1 Ct Ct (gsem_W_bool _ _)
    (gsem_W_bool _ _) (ggsem_ty_of _ _ _ _ _ _ (gsem_W_bool _ _)) It It).
Qed.
