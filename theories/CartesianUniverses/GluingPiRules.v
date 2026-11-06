(** The semantic rules of C4's abstraction and application (GluingSemantic.v).
    An abstraction's clause asks its applications at every renaming; a term
    applied there is glued, by the fundamental lemma's semantic judgment at the
    body, to a computation cofinal with the application's, and the completeness
    model's relation moves it across ([gl_model]). A term's semantic judgment
    gives its type's, since a term's clause holds the type's ([gsem_ty_of_tm]).
    Part (n4d4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, so the family's semantic
    judgment is a premise of application, which reads the type's parts; and
    computations are at every fuel, so the steps of β are a cofinal equivalence
    ([ccof]), where C3 counts them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPiParts,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.GluingPartsStage,
    CartesianUniverses.GluingReflectPath, CartesianUniverses.GluingTeq,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeKanInst,
    CartesianUniverses.NbeRbPi, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.Functionality,
    CartesianUniverses.Inversion, CartesianUniverses.Presupposition,
    CartesianUniverses.SubstLaws, CartesianUniverses.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingPiParts.
From Loquat.CartesianUniverses Require Import GluingPartsElim GluingPartsStage GluingReflectPath GluingTeq
  NbeBeta NbeCofReadings NbeGlueCodes NbeKanInst NbeRbPi NbeRegular NbeRenLaws NbeShiftLaws NbeSubstWk Functionality Inversion Presupposition SubstLaws Substitution.
Import ListNotations.

(** * A term's semantic judgment gives its type's *)

(** A term's relation holds its type's. *)
Lemma glu_tm_gty l G A rho delta P E : glu_ l G A rho delta P E ->
  forall Gamma T u c, E Gamma T u c -> P Gamma T.
Proof.
  intros D; induction D as [rho delta P E SP SE | rho delta P E SP SE | j rho delta P E Hj SP SE
    | A B rho delta PA EA PB EB P E _ _ _ _ SP SE | A B rho delta PA EA PB EB P E _ _ _ _ SP SE
    | A a0 a1 rho delta PA EA P E _ _ SP SE | a T f B rho delta PB EB PT ET PF EF P E _ _ _ _ _ _ _ SP SE
    | a T f B rho delta P E _ _ IH | t rho delta A1 delta1 P E _ _ IH | t rho delta e P E _ SP SE];
    intros Gamma0 T0 u0 c0 He; try exact (IH _ _ _ _ He);
    apply SP; apply SE in He; try exact (proj2 (proj2 (proj1 He))).
  all: destruct He as ((_ & _ & Hy) & H); split; [exact Hy |].
  all: first
    [ destruct H as (T1 & T2 & Eq & Hf & _); exists T1, T2; exact (conj Eq Hf)
    | destruct H as (T1 & t0 & t1 & Eq & Hf & _); exists T1, t0, t1; exact (conj Eq Hf)
    | destruct H as (a1 & T1 & f1 & B1 & Eq & Hf & _); exists a1, T1, f1, B1; exact (conj Eq Hf) ].
Qed.

(** A term glued at a closure, at any level, is in any derivation's relation. *)
Lemma gl_self_lvl l l' A rho delta P E Gamma T u c : cereg rho -> creg c -> glu l A rho delta P E ->
  gl l' A rho delta Gamma T u c -> E Gamma T u c.
Proof.
  intros Gr Rc D H.
  exact (gl_self (max l l') _ _ _ _ _ _ _ _ _ Gr Rc (glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') D)
    (gl_cumu l' _ _ _ _ _ _ _ _ (Nat.le_max_r l l') H)).
Qed.

Theorem gsem_ty_of_tm phi Gamma t A : wf_ty phi Gamma A -> gsem_tm phi Gamma t A -> gsem_ty phi Gamma A.
Proof.
  intros WA It.
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WA)) as (k & Hk).
  apply (gsem_ty_intro _ _ _ k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (Hk _ _ _ _ Hg) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P & E & D0).
  exists P, E; split; [exact D0 |].
  destruct (It _ _ _ _ Hg) as (l & Hl).
  exact (glu_tm_gty _ _ _ _ _ _ _ D0 _ _ _ _ (gl_self_lvl _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) D0 Hl)).
Qed.

(** * Abstraction *)

Theorem gsem_T_lam phi Gamma A B t : wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  gsem_ty phi Gamma A -> gsem_tm phi (A :: Gamma) t B -> gsem_tm phi Gamma (lam t) (TPi A B).
Proof.
  intros WA Ht IA It.
  pose proof (has_ty_wf_ty _ _ _ _ Ht) as WB.
  pose proof (W_pi _ _ _ _ WA WB) as HT.
  destruct (gpi_at _ _ _ _ HT IA (gsem_ty_of_tm _ _ _ _ WB It)) as (l & H).
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hf & Hy).
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (T_lam _ _ _ _ _ WA Ht)) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  eexists; eexists; split; [exact (glu_pi _ _ _ _ _ _ _ _ _ _ _ _ TA TB (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tl, HT' |- *.
  split; [exact (conj (creg_eval _ _ _ Gr) (conj Tl Hy)) |].
  do 2 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hf |]].
  intros xi Theta Hxi Wt b x Hx Hb Hbt.
  assert (Hxi' : ren_ok xi (dctx dvar Delta) Theta) by (rewrite dctx_id; exact Hxi).
  pose proof (genv_later dvar xi _ _ _ _ _ _ _ Hg Hxi' Wt) as Hg'.
  pose proof (ty_later dvar xi tau delta A) as E1; rewrite ty_dsubst_id in E1.
  rewrite E1 in Hb, Hbt.
  pose proof (genv_cons _ _ _ _ _ _ A b x l Hg' WA Hx Hbt (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr TA Hb)) as Hc.
  destruct (It _ _ _ _ Hc) as (l1 & Gt).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WB) Hc) as (k & C).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ht Hc) as Pt.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
  pose proof (cereg_ren xi _ (cereg_shift dvar _ Gr)) as Gr'.
  pose proof (cereg_ccons _ _ Rx Gr') as Gc.
  assert (Rc' : creg (capp (cren xi (ceval (lam t) rho delta)) x)) by exact (creg_app _ _ (creg_ren _ _ (creg_eval _ _ _ Gr)) Rx).
  assert (Ee : comp_eq (cren xi (ceval (lam t) rho delta)) (ceval (lam t) (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta))).
  { refine (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ Gr))) (comp_eq_shift_eval _ _ _ _ Gr))) (comp_eq_ren_eval _ _ _ _)). }
  assert (Cc : ccof (ceval t (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta)) (capp (cren xi (ceval (lam t) rho delta)) x)).
  { refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_app_lam _ _ _ _ Gr' Rx)) (ccof_comp_eq _ _ (comp_eq_app _ _ _ _ (comp_eq_sym _ _ Ee) (comp_eq_refl _)))). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gc C (cper_r_ccof _ _ _ _ _ _ Gc Rc' Cc Pt) Gt) as G.
  refine (gl_self_lvl _ _ _ _ _ _ _ _ _ _ _ Gc Rc' (TB xi dvar x Hx) _).
  pose proof (ty_later_up dvar xi tau delta B b) as E2; rewrite ty_dsubst_id in E2.
  rewrite E2.
  pose proof (tm_later dvar xi tau delta (lam t)) as E3; rewrite tm_dsubst_id in E3; cbn [tm_dsubst tm_subst] in E3.
  rewrite E3.
  pose proof (gl_typed _ _ _ _ _ _ _ _ (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr TA Hb)) as Tb.
  pose proof Hg' as (Hs & _).
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg' _ WA) as WA'.
  pose proof (C_cons _ _ _ Wt WA') as Wc.
  pose proof (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ Ht Hs) (subst_ok_up _ _ _ _ _ (genv_ok _ _ _ _ _ _ Hg') Wc) Wc) as Tt.
  pose proof (E_app_beta _ _ _ _ _ _ WA' Tt Tb) as Eb.
  rewrite ty_subst1_up, tm_subst1_up in Eb.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gc G (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eb)))) (E_sym _ _ _ _ _ Eb)).
Qed.

(** * Application *)

Theorem gsem_T_app phi Gamma A B t u : has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
  gsem_ty phi (A :: Gamma) B -> gsem_tm phi Gamma t (TPi A B) -> gsem_tm phi Gamma u A ->
  gsem_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  intros Tt Tu IB It Iu.
  pose proof (has_ty_wf_ty _ _ _ _ Tt) as HT.
  destruct (wf_pi_inv _ _ _ _ HT) as (WA & WB).
  destruct (gpi_at _ _ _ _ HT (gsem_ty_of_tm _ _ _ _ WA Iu) IB) as (l & H).
  intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hf & _).
  pose proof Hg as (_ & _ & HD & Gr & _).
  destruct (It _ _ _ _ Hg) as (l1 & Gt); cbn [ty_dsubst ty_subst] in Gt.
  destruct (Iu _ _ _ _ Hg) as (l2 & Gu).
  pose (L := max l (max l1 l2)).
  assert (L0 : l <= L) by (unfold L; apply Nat.le_max_l).
  assert (L1 : l1 <= L) by (unfold L; etransitivity; [apply Nat.le_max_l | apply Nat.le_max_r]).
  assert (L2 : l2 <= L) by (unfold L; etransitivity; [apply Nat.le_max_r | apply Nat.le_max_r]).
  pose proof (fun xi s => glu_cumu l _ _ _ _ _ _ L0 (TA xi s)) as TA'.
  pose proof (fun xi s x Hx => glu_cumu l _ _ _ _ _ _ L0 (TB xi s x Hx)) as TB'.
  pose proof (ceenv_ren_id_shift _ Gr) as Ei.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (creg_eval u _ delta Gr) as Rx.
  pose proof (creg_eval t _ delta Gr) as Rt.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg) as Px.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg) as Yu.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ Ei) (seq_sym _ _ (dcomp_id_l _)) Rx (comp_eq_refl _)
    (gl_cumu _ _ _ _ _ _ _ _ _ L2 Gu)) as Gu1.
  pose proof (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr TA' Gu1) as Ho.
  assert (Hout : gout (gea l A rho delta) (fun n => n) dvar Delta
      (ty_ren (fun n => n) (ty_subst tau (ty_dsubst delta A))) (tm_subst tau (tm_dsubst delta u)) (ceval u rho delta))
    by (rewrite ty_ren_id; exact Ho).
  assert (Hy1 : gtie Delta (ty_ren (fun n => n) (ty_subst tau (ty_dsubst delta A))) (tm_subst tau (tm_dsubst delta u)) (ceval u rho delta))
    by (rewrite ty_ren_id; exact Yu).
  pose proof (gl_pi_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rt TA' TB' Hf (gl_cumu _ _ _ _ _ _ _ _ _ L1 Gt) _ _ (ren_ok_id _) HD _ _
    (cper_eenv _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ Ei) (seq_sym _ _ (dcomp_id_l _)) Px) Hout Hy1) as R.
  rewrite tm_ren_id, ty_ren_up_id in R.
  (* Along the model, to the instance's closure. *)
  pose proof (genv_cons _ _ _ _ _ _ A _ _ l2 Hg WA Px Yu Gu) as Hc.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WB) Hc) as (k & C).
  pose proof (cereg_ccons _ _ Rx Gr) as Gc.
  pose proof (cereg_ccons _ _ Rx G1) as Gc1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gc1 Gc (ceenv_ccons _ _ _ _ (comp_eq_refl _) Ei) (dcomp_id_l _)
    (creg_app _ _ Rt Rx) (comp_eq_app _ _ _ _ (comp_eq_ren_id _) (comp_eq_refl _)) R) as R1.
  pose proof (T_app _ _ _ _ _ _ Tt Tu) as Tp.
  pose proof (cteq_sym _ _ _ _ _ _ _ Gr Gc (cteq_subst1_inst _ _ _ _ _ Gr C)) as C1.
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_app _ _ Rt Rx) (ccof_eval_app _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Tp Hg)) as Pc.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C1 Pc R1) as G.
  eexists; rewrite ty_dsubst_subst1, ty_subst_subst1; cbn [tm_dsubst tm_subst]; exact G.
Qed.

(** * Examples *)

(** The identity on [bool] is glued at the empty context, and so is its
    application to [true]. *)
Example gsem_id_app rho : cereg rho ->
  exists l, gl l TBool rho dvar [] TBool (app (lam (var 0)) ttrue) (ceval (app (lam (var 0)) ttrue) rho dvar).
Proof.
  intros Gr.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  pose proof (C_cons _ _ _ (C_nil []) HB) as Wc.
  pose proof (T_var _ _ 0 _ Wc (in_here _ _)) as Tv.
  assert (Hv : gsem_tm [] [TBool] (var 0) TBool).
  { exact (gsem_var [] [TBool] 0 TBool (in_here _ _)). }
  pose proof (gsem_T_lam [] [] TBool TBool (var 0) HB Tv (gsem_W_bool _ _) Hv) as Hl.
  destruct (gsem_T_app [] [] TBool TBool (lam (var 0)) ttrue (T_lam _ _ _ _ _ HB Tv) (T_true _ _ (C_nil _))
    (gsem_W_bool _ _) Hl (gsem_T_true _ _) _ _ _ _ (genv_nil _ Gr)) as (l & H).
  exists l; exact H.
Qed.
