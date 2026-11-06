(** The semantic rules of C4's abstraction and application (GluingSemantic.v).
    An abstraction's clause asks its applications at every renaming; a term
    applied there is glued, by the semantic judgment at the body, to a
    computation cofinal with the application's, and the completeness model's
    relation moves it across ([gl_model]). Application reads the parts that its
    function's clause names, not the instance's, so it needs no judgment at the
    family: the argument, glued at a type glued to the domain's closure, is
    glued at that clause's domain ([gl_at_type]). Part (n4d4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, so abstraction's family has its
    own semantic judgment as a premise (decision of 2026-11-06 in
    docs/process/decisions.md); and computations are at every fuel, so the steps
    of β are a cofinal equivalence ([ccof]), where C3 counts them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPiParts,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.GluingPartsStage,
    CartesianUniverses.GluingReflectPath, CartesianUniverses.GluingTeq,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.Functionality,
    CartesianUniverses.Inversion, CartesianUniverses.Presupposition,
    CartesianUniverses.SubstLaws, CartesianUniverses.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingPiParts.
From Loquat.CartesianUniverses Require Import GluingPartsElim GluingPartsStage GluingReflectPath GluingTeq
  NbeBeta NbeSemComplete NbeCofReadings NbeGlueCodes NbeRbPi NbeRegular NbeRenLaws NbeShiftLaws NbeSubstWk Functionality Inversion Presupposition SubstLaws Substitution.
Import ListNotations.

(** * Abstraction *)

Theorem gsem_T_lam phi Gamma A B t : wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> gsem_tm phi (A :: Gamma) t B ->
  gsem_tm phi Gamma (lam t) (TPi A B).
Proof.
  intros WA Ht IA IB It.
  pose proof (has_ty_wf_ty _ _ _ _ Ht) as WB.
  pose proof (W_pi _ _ _ _ WA WB) as HT.
  destruct (gpi_at _ _ _ _ HT IA IB) as (l & H).
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hf & Hy).
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (T_lam _ _ _ _ _ WA WB Ht)) as Tl.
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
  destruct (gsem_tm_inst _ _ _ _ IB It _ _ _ _ Hc) as (l1 & Gt).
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
  refine (gl_self _ _ _ _ _ _ _ _ _ _ _ Gc Rc' (TB xi dvar x Hx) _).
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

(** A term related to a closure is related to any type related to it. *)
Lemma gtie_rel Gamma T T' A rho delta u c : cereg rho -> gty_rel Gamma T A rho delta -> gty_rel Gamma T' A rho delta ->
  gtie Gamma T u c -> gtie Gamma T' u c.
Proof.
  intros Gr H H' Hy tau xi Delta Hxi Wd.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as G1.
  destruct (H _ _ _ Hxi Wd) as (l & C).
  destruct (H' _ _ _ Hxi Wd) as (l' & C').
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE G1 C) (Hy _ _ _ Hxi Wd)) as P.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 GE (cteq_sym _ _ _ _ _ _ _ GE G1 C')) P).
Qed.

(** What a term glued at a Π or Σ type gives through the model: its closure's
    parts, at any level above a given one, and the type's parts in them. *)
Lemma gbind_parts (K : ty -> ty -> ty) phi Gamma Delta tau rho delta A B l m X u c :
  (forall k P E, glu k (K A B) rho delta P E -> exists PA EA PB EB,
     (forall xi s, glu k A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
     (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
        glu k B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
     forall T v d, E Delta T v d -> exists T1 T2, gfam A rho delta PA EA PB Delta T1 T2) ->
  wf_ty phi Gamma (K A B) -> genv phi Gamma Delta tau rho delta -> creg c ->
  gl l (K A B) rho delta Delta X u c ->
  exists L PA EA PB EB T1 T2, l <= L /\ m <= L /\
    (forall xi s, glu L A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu L B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
    gfam A rho delta PA EA PB Delta T1 T2.
Proof.
  intros KI HT Hg Rc Gt; pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HT) Hg) as (k & (R & D)).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (KI _ _ _ D0) as (PA & EA & PB & EB & DA & DB & SE).
  destruct (SE _ _ _ (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr Rc D0 Gt)) as (T1 & T2 & Hf).
  exists (max k (max l m)), PA, EA, PB, EB, T1, T2.
  split; [etransitivity; [apply Nat.le_max_l | apply Nat.le_max_r] |].
  split; [etransitivity; [apply Nat.le_max_r | apply Nat.le_max_r] |].
  split; [intros xi s; exact (glu_cumu k _ _ _ _ _ _ (Nat.le_max_l _ _) (DA xi s)) |].
  split; [intros xi s x Hx; exact (glu_cumu k _ _ _ _ _ _ (Nat.le_max_l _ _) (DB xi s x Hx)) | exact Hf].
Qed.

(** A Π type's clause, for [gbind_parts]. *)
Lemma gpi_clause A B rho delta Delta k P E : glu k (TPi A B) rho delta P E -> exists PA EA PB EB,
  (forall xi s, glu k A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu k B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
  forall T v d, E Delta T v d -> exists T1 T2, gfam A rho delta PA EA PB Delta T1 T2.
Proof.
  intros D; destruct (glu_pi_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & _ & SE).
  exists PA, EA, PB, EB; split; [exact DA | split; [exact DB |]].
  intros T v d He; destruct (proj1 (SE _ _ _ _) He) as (_ & T1 & T2 & _ & Hf & _); exists T1, T2; exact Hf.
Qed.

Theorem gsem_T_app phi Gamma A B t u : has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
  gsem_tm phi Gamma t (TPi A B) -> gsem_tm phi Gamma u A ->
  gsem_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  intros Tt Tu It Iu Delta tau rho delta Hg.
  pose proof (has_ty_wf_ty _ _ _ _ Tt) as HT.
  destruct (wf_pi_inv _ _ _ _ HT) as (WA & WB).
  pose proof Hg as (_ & _ & HD & Gr & _).
  destruct (It _ _ _ _ Hg) as (l1 & X & Gt); cbn [tm_dsubst tm_subst].
  destruct (Iu _ _ _ _ Hg) as (l2 & Y & Gu).
  pose proof (creg_eval u _ delta Gr) as Rx.
  pose proof (creg_eval t _ delta Gr) as Rt.
  (* The parts that the function's clause names. *)
  destruct (gbind_parts TPi _ _ _ _ _ _ A B l1 l2 _ _ _ (fun k P E => gpi_clause A B rho delta Delta k P E) HT Hg Rt Gt)
    as (L & PA & EA & PB & EB & T1 & T2 & L1 & L2 & TA' & TB' & Hf).
  (* The argument, at the clause's domain. *)
  pose proof (ceenv_ren_id_shift _ Gr) as Ei.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg) as Px.
  assert (Hy1 : gtie Delta T1 (tm_subst tau (tm_dsubst delta u)) (ceval u rho delta))
    by exact (gtie_rel _ _ _ _ _ _ _ _ Gr (genv_ty_rel _ _ _ _ _ _ _ WA Hg) (proj1 Hf) (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg)).
  pose proof (gl_pi_app_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr Rt HD Ei (dcomp_id_l _) TA' TB' Hf
    (gl_cumu _ _ _ _ _ _ _ _ _ L1 Gt) Px (gl_cumu _ _ _ _ _ _ _ _ _ L2 Gu) (fun _ => Hy1)) as G0.
  (* Along the model, to the instance's closure. *)
  pose proof (cereg_ccons _ _ Rx Gr) as Gc.
  pose proof (cereg_ccons _ _ Rx G1) as Gc1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gc1 Gc (ceenv_ccons _ _ _ _ (comp_eq_refl _) Ei) (dcomp_id_l _)
    (creg_app _ _ Rt Rx) (comp_eq_app _ _ _ _ (comp_eq_ren_id _) (comp_eq_refl _)) G0) as R1.
  destruct (genv_family_at _ _ _ _ _ _ _ _ _ WB Tu Hg) as (k' & C1).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_app _ _ Rt Rx) (ccof_eval_app _ _ _ _ Gr)
    (genv_tm_cper _ _ _ _ _ _ _ _ (T_app _ _ _ _ _ _ Tt Tu) Hg)) as Pc.
  eexists; eexists; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C1 Pc R1).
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
  pose proof (gsem_T_lam [] [] TBool TBool (var 0) HB Tv (gsem_W_bool _ _) (gsem_W_bool _ _) Hv) as Hl.
  destruct (gsem_T_app [] [] TBool TBool (lam (var 0)) ttrue (T_lam _ _ _ _ _ HB (W_bool _ _ Wc) Tv)
    (T_true _ _ (C_nil _))
    Hl (gsem_T_true _ _) _ _ _ _ (genv_nil _ Gr)) as (l & T & H).
  destruct (gsem_W_bool [] []) as (k & HT).
  exists l; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (HT _ _ _ _ (genv_nil _ Gr)) H).
Qed.
