(** The semantic rules of C4's pairs and projections (GluingSemantic.v). A pair
    is glued at the parts of its Σ type at every renaming: its components are
    glued at instances of those parts, and the completeness model's relation
    moves them across the computations that the projections of the pair reach
    ([gl_model]), as a function's application does in GluingPiRules.v. The
    projections read the parts that their argument's clause names, not the
    instance's, so they need no judgment at the family. Part (n4d4c) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: as in GluingPiRules.v, levels stand where C3 has shapes, and
    computations are at every fuel, so the steps of β are a cofinal equivalence
    ([ccof]), where C3 counts them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPiRules,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.GluingReflectPath,
    CartesianUniverses.GluingReflectSigma, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.NbeSemSigmaRel, CartesianUniverses.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingPiRules.
From Loquat.CartesianUniverses Require Import GluingPartsElim GluingReflectPath GluingReflectSigma
  NbeRbPi NbeRenLaws NbeSemComplete NbeSemSigmaRel Presupposition.
Import ListNotations.

(** * Projections *)

(** A Σ type's clause, for [gbind_parts]. *)
Lemma gsigma_clause A B rho delta Delta k P E : glu k (TSigma A B) rho delta P E -> exists PA EA PB EB,
  (forall xi s, glu k A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu k B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
  forall T v d, E Delta T v d -> exists T1 T2, gfam A rho delta PA EA PB Delta T1 T2.
Proof.
  intros D; destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & _ & SE).
  exists PA, EA, PB, EB; split; [exact DA | split; [exact DB |]].
  intros T v d He; destruct (proj1 (SE _ _ _ _) He) as (_ & T1 & T2 & _ & Hf & _); exists T1, T2; exact Hf.
Qed.

Theorem gsem_T_fst phi Gamma A B t : has_ty phi Gamma t (TSigma A B) ->
  gsem_tm phi Gamma t (TSigma A B) -> gsem_tm phi Gamma (fst t) A.
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof (has_ty_wf_ty _ _ _ _ Tt) as HT.
  destruct (wf_sigma_inv _ _ _ _ HT) as (WA & _).
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (It _ _ _ _ Hg) as (l1 & X & Gt); cbn [tm_dsubst tm_subst].
  pose proof (creg_eval t _ delta Gr) as Rt.
  destruct (gbind_parts TSigma _ _ _ _ _ _ A B l1 0 _ _ _ (fun k P E => gsigma_clause A B rho delta Delta k P E) HT Hg Rt Gt)
    as (L & PA & EA & PB & EB & T1 & T2 & L1 & _ & TA & TB & Hf).
  pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rt TA TB Hf (gl_cumu _ _ _ _ _ _ _ _ _ L1 Gt)) as G0.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 Gr (ceenv_ren_id_shift _ Gr) (dcomp_id_l _)
    (creg_fst _ Rt) (comp_eq_refl _) G0) as R1.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hg) as (k & C).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_fst _ Rt) (ccof_eval_fst _ _ _ Gr)
    (genv_tm_cper _ _ _ _ _ _ _ _ (T_fst _ _ _ _ _ Tt) Hg)) as Pc.
  eexists; eexists; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pc R1).
Qed.

(** A term's relation to a computation holds of any cofinal one. *)
Lemma gtie_ccof Gamma T u c c' : creg c' -> ccof c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros R C H tau xi Delta Hxi Wd.
  exact (cper_r_ccof _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k)) (creg_ren xi _ (creg_shift tau _ R))
    (ccof_ren xi _ _ (ccof_shift tau _ _ C)) (H _ _ _ Hxi Wd)).
Qed.

Theorem gsem_T_snd phi Gamma A B t : has_ty phi Gamma t (TSigma A B) ->
  gsem_tm phi Gamma t (TSigma A B) -> gsem_tm phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof (has_ty_wf_ty _ _ _ _ Tt) as HT.
  destruct (wf_sigma_inv _ _ _ _ HT) as (WA & WB).
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (It _ _ _ _ Hg) as (l1 & X & Gt); cbn [tm_dsubst tm_subst].
  pose proof (creg_eval t _ delta Gr) as Rt.
  destruct (gbind_parts TSigma _ _ _ _ _ _ A B l1 0 _ _ _ (fun k P E => gsigma_clause A B rho delta Delta k P E) HT Hg Rt Gt)
    as (L & PA & EA & PB & EB & T1 & T2 & L1 & _ & TA & TB & Hf).
  pose proof (T_fst _ _ _ _ _ Tt) as Tf.
  pose proof (creg_fst _ Rt) as Rf.
  assert (Hy : gtie Delta T1 (fst (tm_subst tau (tm_dsubst delta t))) (cfst (ceval t rho delta))).
  { exact (gtie_ccof _ _ _ _ _ Rf (ccof_eval_fst _ _ _ Gr)
      (gtie_rel _ _ _ _ _ _ _ _ Gr (genv_ty_rel _ _ _ _ _ _ _ WA Hg) (proj1 Hf) (genv_tm_tie _ _ _ _ _ _ _ _ Tf Hg))). }
  pose proof (gl_snd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rt TA TB Hf (gl_cumu _ _ _ _ _ _ _ _ _ L1 Gt) Hy) as G0.
  pose proof (ceenv_ren_id_shift _ Gr) as Ei.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rf G1) (cereg_ccons _ _ Rf Gr)
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) Ei) (dcomp_id_l _) (creg_snd _ Rt) (comp_eq_refl _) G0) as R1.
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr Rf (ccof_eval_fst _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Tf Hg)) as Px.
  destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ WB Hg Px) as (k & C).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_snd _ Rt) (ccof_eval_snd _ _ _ Gr)
    (genv_tm_cper _ _ _ _ _ _ _ _ (T_snd _ _ _ _ _ Tt) Hg)) as Pc.
  eexists; eexists; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rf Gr) Gr C Pc R1).
Qed.

(** * Pairs *)

(** The typing of a pair's components, at an instance. *)
Lemma genv_pair_typed phi Gamma Delta tau rho delta A B u v : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) -> genv phi Gamma Delta tau rho delta ->
  wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)) /\
  wf_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)) /\
  has_ty [] Delta (tm_subst tau (tm_dsubst delta u)) (ty_subst tau (ty_dsubst delta A)) /\
  has_ty [] Delta (tm_subst tau (tm_dsubst delta v))
    (ty_subst1 (tm_subst tau (tm_dsubst delta u)) (ty_subst (up tau) (ty_dsubst delta B))).
Proof.
  intros WA WB Tu Tv Hg.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ (W_sigma _ _ _ _ WA WB)) as HS.
  cbn [ty_dsubst ty_subst] in HS; destruct (wf_sigma_inv _ _ _ _ HS) as (WA0 & WB0).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tv) as Tv0.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Tv0.
  exact (conj WA0 (conj WB0 (conj (genv_has_ty _ _ _ _ _ _ Hg _ _ Tu) Tv0))).
Qed.

Theorem gsem_T_pair phi Gamma A B u v : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B ->
  gsem_tm phi Gamma u A -> gsem_tm phi Gamma v (ty_subst1 u B) ->
  gsem_tm phi Gamma (pair u v) (TSigma A B).
Proof.
  intros WA WB Tu Tv IA IB Iu Iv.
  pose proof (W_sigma _ _ _ _ WA WB) as HT.
  pose proof (T_pair _ _ _ _ _ _ WA WB Tu Tv) as Tp.
  destruct (gsigma_at _ _ _ _ HT IA IB) as (l & H).
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hf & Hy).
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tp) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tp Hg) as Pp.
  pose proof (creg_eval (pair u v) _ delta Gr) as Rc.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  destruct (genv_pair_typed _ _ _ _ _ _ _ _ _ _ WA WB Tu Tv Hg) as (WA0 & WB0 & Tu0 & Tv0).
  eexists; eexists; split; [exact (glu_sigma _ _ _ _ _ _ _ _ _ _ _ _ TA TB (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tl, HT' |- *.
  split; [exact (conj Rc (conj Tl Hy)) |].
  do 2 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hf |]].
  split; [intros xi; exact (proj1 (cper_sigma_ren _ _ _ _ _ xi Gr Pp)) |].
  split.
  - (* The first projection, at the identity. *)
    destruct (gsem_tm_inst _ _ _ _ IA Iu _ _ _ _ Hg) as (l1 & Gu).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hg) as (k & C).
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr (creg_fst _ Rc) (ccof_sym _ _ (ccof_fst_pair u v rho delta Gr))
      (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg)) as Pu.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pu Gu) as M.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr))
      (seq_sym _ _ (dcomp_id_l _)) (creg_fst _ Rc) (comp_eq_refl _) M) as M1.
    refine (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 (creg_fst _ Rc) (TA (fun n => n) dvar)
      (gl_conv _ _ _ _ _ _ _ _ _ _ G1 M1 (TE_refl _ _ _ WA0) _)).
    exact (E_sym _ _ _ _ _ (E_fst_beta _ _ _ _ _ _ WA0 WB0 Tu0 Tv0)).
  - (* The second projection, at a renaming. *)
    intros xi Theta Hxi Wt x Hx Ex Hb Hbt.
    assert (Hxi' : ren_ok xi (dctx dvar Delta) Theta) by (rewrite dctx_id; exact Hxi).
    pose proof (genv_later dvar xi _ _ _ _ _ _ _ Hg Hxi' Wt) as Hg'.
    pose proof (ty_later dvar xi tau delta A) as E1; rewrite ty_dsubst_id in E1.
    pose proof (tm_later dvar xi tau delta (pair u v)) as E3; rewrite tm_dsubst_id in E3.
    cbn [tm_dsubst tm_subst] in E3.
    rewrite E1 in Hb, Hbt; rewrite E3 in Hb, Hbt |- *.
    pose proof (genv_cons _ _ _ _ _ _ A _ x l Hg' WA Hx Hbt (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr TA Hb)) as Hc.
    destruct IB as (k1 & IB0).
    pose proof (IB0 _ _ _ _ Hc) as Hy1.
    destruct (Iv _ _ _ _ Hg') as (l2 & T0 & Gv).
    pose proof (cereg_ren xi _ (cereg_shift dvar _ Gr)) as Gr'.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    pose proof (cereg_ccons _ _ Rx Gr') as Gc.
    (* The pair's computation, at the renaming. *)
    assert (Ee : comp_eq (cren xi (ceval (pair u v) rho delta))
        (ceval (pair u v) (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta))).
    { refine (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ Gr)))
        (comp_eq_shift_eval _ _ _ _ Gr))) (comp_eq_ren_eval _ _ _ _)). }
    assert (Cf : ccof x (ceval u (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta))).
    { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_trans _ _ _ Ex (comp_eq_trans _ _ _ (comp_eq_ren_fst _ _) (comp_eq_fst _ _ Ee))))
        (ccof_fst_pair _ _ _ _ Gr')). }
    assert (Cs : ccof (ceval v (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)) (cren xi (csnd (ceval (pair u v) rho delta)))).
    { refine (ccof_sym _ _ (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_trans _ _ _ (comp_eq_ren_snd _ _) (comp_eq_snd _ _ Ee)))
        (ccof_snd_pair _ _ _ _ Gr'))). }
    pose proof (creg_eval u _ (dcomp dvar delta) Gr') as Ru.
    pose proof (creg_ren xi _ (creg_snd _ Rc)) as Rs.
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr' Ru Cf Hx) as Px.
    destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ WB Hg' Px) as (k2 & C2).
    pose proof (cteq_sym _ _ _ _ _ _ _ Gc Gr' C2) as Cb.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr' Gc Cb) (genv_tm_cper _ _ _ _ _ _ _ _ Tv Hg')) as Pv.
    pose proof (cper_r_ccof _ _ _ _ _ _ Gc Rs Cs Pv) as Pv'.
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gc Hy1 (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr' Gc Cb Pv' Gv)) as G.
    refine (gl_self _ _ _ _ _ _ _ _ _ _ _ Gc Rs (TB xi dvar x Hx) _).
    pose proof (ty_later_up dvar xi tau delta B (fst (pair (tm_subst (fun n => tm_ren xi (tm_dsubst dvar (tau n))) (tm_dsubst (dcomp dvar delta) u))
      (tm_subst (fun n => tm_ren xi (tm_dsubst dvar (tau n))) (tm_dsubst (dcomp dvar delta) v))))) as E2.
    rewrite ty_dsubst_id in E2; rewrite E2.
    destruct (genv_pair_typed _ _ _ _ _ _ _ _ _ _ WA WB Tu Tv Hg') as (WA1 & WB1 & Tu1 & Tv1).
    pose proof (E_fst_beta _ _ _ _ _ _ WA1 WB1 Tu1 Tv1) as Ef.
    pose proof (E_snd_beta _ _ _ _ _ _ WA1 WB1 Tu1 Tv1) as Es.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ Wt WB1 Tu1 (E_sym _ _ _ _ _ Ef)) as Ety.
    pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ Es) Ety) as Eb.
    rewrite ty_subst1_up in Eb.
    exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gc G (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eb)))) Eb).
Qed.

(** * Examples *)

(** The second projection of a pair of booleans is glued at the empty context. *)
Example gsem_snd_pair rho : cereg rho ->
  exists l, gl l TBool rho dvar [] TBool (snd (pair ttrue tfalse)) (ceval (snd (pair ttrue tfalse)) rho dvar).
Proof.
  intros Gr.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  pose proof (C_cons _ _ _ (C_nil []) HB) as Wc.
  pose proof (W_bool _ _ Wc) as HB1.
  pose proof (T_true [] [] (C_nil [])) as Tt.
  pose proof (T_false [] [] (C_nil [])) as Tf.
  assert (Hp : gsem_tm [] [] (pair ttrue tfalse) (TSigma TBool TBool)).
  { exact (gsem_T_pair [] [] TBool TBool ttrue tfalse HB HB1 Tt Tf (gsem_W_bool _ _) (gsem_W_bool _ _)
      (gsem_T_true _ _) (gsem_T_false _ _)). }
  destruct (gsem_T_snd [] [] TBool TBool (pair ttrue tfalse) (T_pair _ _ _ _ _ _ HB HB1 Tt Tf) Hp
    _ _ _ _ (genv_nil _ Gr)) as (l & T & H).
  destruct (gsem_W_bool [] []) as (k & HT).
  exists l; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (HT _ _ _ _ (genv_nil _ Gr)) H).
Qed.
