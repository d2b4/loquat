(** The model's part of gluing C4's [s1ind] along the tube of a stuck composition in the
    circle (part (n4d7b3d2c1) of C4's Norm, docs/plans/c4-norm.md), as NbeS1indBaseVar.v's
    at the base: at a point of the tube where the cofibration holds, the [s1ind] of the
    variable with the rule weakened, read at the environment extended by the tube there, as
    GluingS1indIh.v's motive reads it, related at the motive to the [s1ind] that [s1ind_comt]
    (NbeHcomS1ind.v) reads along the tube, at the type of NbeS1indVar.v's [s1var] there
    ([s1tube_var]), and the two closures equal, at one level over the points
    ([s1tube_teq]). Both come from NbeS1indSub.v's substitution along the tube, related to
    itself, with its right side moved to the terms its entries evaluate ([s1tube_sub], by
    NbeS1indBaseVar.v's [csub_per_r_move]), the variable to the tube at the point by
    NbeFillS1.v's [ccof_tube_cs1envp].

    Source: Written here, after C4's NbeS1indBaseVar.v, at the tube's stages.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianUniverses Require Export NbeS1indBaseVar.
From Loquat.CartesianUniverses Require Import NbeFundamentalEnv NbeKanLeftSubst NbeKanLineCong NbeSbS1 Typing.

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (delta : stage) (rho : cenv) (C : ty) (b l : tm)
  (X : comp) (r : dim) (a : cof).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta var rho var rho)
  (HC : wf_ty phi (TS1 :: Gamma) C) (Hb : has_ty phi Gamma b (ty_subst1 tbase C))
  (Hp : has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b))
  (RX : creg X) (PS : s1parts X r a (chtube X) (chbase X) a).

(** As in GluingS1indCom.v: the base's and the line's stages, the branches and the
    environment of [s1ind_comt], the type of the instance of [s1var] along the tube and the
    [s1ind] there; the environment and the stage at the point [y], the environment extended
    by the tube there, as GluingS1indExt.v's [genv_stuck_tube] extends it, the [s1ind] of
    the variable with the rule weakened, and the substitution of [s1var] that gives it. *)
Local Notation d := (dcomp dvar delta).
Local Notation zeta := (dcomp dshift (dcomp dvar delta)).
Local Notation wb := (comp_shift dvar (ceval b rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation TT := (ty_subst (scons tube (s1sub tube zeta var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta C))).
Local Notation Tt := (s1ind (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C))) (tm_dshift (var 2))
  (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) tube).
Local Notation Es s := (cenv_shift s env).
Local Notation Dy s y := (dscons y (dcomp s dvar)).
Local Notation Et s y := (ccons (comp_shift (dscons y s) (chtube X)) (cenv_shift s%function rho)).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b) (tm_ren S l) (var 0)).
Local Notation tauR := (scons (var 0) (scons (tm_dsubst zeta (tm_ren S (plam l)))
  (scons (tm_dsubst zeta (tm_ren S b)) (fun k => var (S k))))).

Let HV : cv_ty phi (TS1 :: Gamma) C := proj1 (proj2 cfundamental) _ _ _ HC.
Let HCv : csv phi (TS1 :: Gamma) C C := ckv_csv _ _ _ _ (proj1 HV).
Let KC : ckanv phi (TS1 :: Gamma) C C := ckanv_of_ckv _ _ _ _ (proj1 HV).
Let Hbs : csem_tm_eq phi Gamma b b (s1vbase C) := csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Hb).
Let Hps : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b) :=
  csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Hp).
Let Rt : creg (chtube X) := proj1 (creg_tube_base _ RX).
Let Ru : creg (chbase X) := proj2 (creg_tube_base _ RX).
Let Rb : creg wb := creg_shift _ _ (creg_eval _ _ _ G).
Let Rl : creg wl := creg_shift _ _ (creg_eval _ _ _ G).
Let E0 : cereg env := cereg_cs1env _ _ _ _ RX Rb Rl (cereg_shift _ _ G).

Section Point.

Variables (s : stage) (y : dim).
Hypothesis (Ha : Semantics.sat (dcomp s dvar) a).

Local Notation Es := (Es s).
Local Notation Dy := (Dy s y).
Local Notation Et := (Et s y).

Let E1 : cereg Es := cereg_shift _ _ E0.
Let Gt : cereg Et := cereg_ccons _ _ (creg_shift _ _ Rt) (cereg_shift _ _ G).

(** The point's stage, read through the line's. *)
Lemma s1tube_seq : seq (dcomp Dy zeta) (dcomp s delta).
Proof. intros n; unfold dcomp; rewrite !dsubst_comp; reflexivity. Qed.

(** * The substitution along the tube, its right side moved to the terms *)

(** A branch of [s1ind_comt]'s environment at the point, on the right of a relation, is the
    branch's term read past the tube. *)
Lemma s1tube_r_term Y c u : cper Y Es Dy c (comp_shift s (comp_shift dvar (ceval u rho delta))) ->
  cper Y Es Dy c (ceval (tm_dsubst zeta (tm_ren S u)) Et Dy).
Proof.
  intros P.
  apply (cper_r_eq _ _ _ _ _ _ E1 (creg_shift _ _ (creg_eval _ _ _ G)) (comp_eq_shift_comp _ _ _ (creg_eval _ _ _ G))) in P.
  apply (cper_r_eq _ _ _ _ _ _ E1 (creg_eval _ _ _ (cereg_shift _ _ G)) (comp_eq_shift_eval _ _ _ _ G)) in P.
  assert (Q : seq (dcomp (dcomp s dvar) delta) (dcomp Dy zeta))
    by (intros n; unfold dcomp; rewrite !dsubst_comp; reflexivity).
  apply (cper_r_eq _ _ _ _ _ (ceval u (cenv_shift s rho) (dcomp Dy zeta)) E1 (creg_eval _ _ _ (cereg_shift _ _ G))
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_seq _ _ _ G (dcomp_id_r s)) Q)) in P.
  apply (cper_r_sim _ _ _ _ _ _ E1 (creg_eval _ _ _ Gt) (csim_ren_cons _ _ _ _)) in P.
  exact (cper_r_sim _ _ _ _ _ _ E1 (creg_eval _ _ _ Gt) (csim_dsubst_at zeta _ Et Dy) P).
Qed.

(** NbeS1indSub.v's substitution along the tube at the point, related to itself, with its
    right side moved to the terms its entries evaluate, read past the tube. *)
Theorem s1tube_sub :
  csub_per (s1vctx (ty_dsubst zeta C) (dctx zeta Gamma)) Dy (s1sub tube zeta var) Es tauR Et.
Proof.
  pose proof (s1v_sub_tube phi Gamma delta dvar var var rho rho Hs G G E C b b l l HCv Hbs Hps X (chtube X) (chbase X)
    r a a RX Rt Ru PS s y Ha) as H.
  rewrite !tm_subst_id in H.
  refine (csub_per_r_move _ _ _ _ _ _ _ _ _ H).
  intros [| [| [| n]]] Y c P; cbn [s1sub scons] in P |- *.
  - apply (cper_r_ccof _ _ _ _ _ _ E1 (creg_shift _ _ Rt) (ccof_tube_cs1envp _ _ _ _ _ _ _ Rt Ru Rb Rl (cereg_shift _ _ G))) in P.
    exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_eval _ _ _ Gt) (ccof_sym _ _ (ccof_var 0 _ _ Gt)) P).
  - apply s1tube_r_term; exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_shift _ _ Rl) (ccof_var 3 _ _ E1) P).
  - apply s1tube_r_term; exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_shift _ _ Rb) (ccof_var 2 _ _ E1) P).
  - unfold s1line_rest in P; cbn [tm_dsubst tm_ren] in P.
    apply (cper_r_ccof _ _ _ _ _ _ E1 (creg_shift _ _ (cereg_shift _ _ G n)) (ccof_var (4 + n) _ _ E1)) in P.
    apply (cper_r_eq _ _ _ _ _ _ E1 (creg_shift _ _ (G n)) (comp_eq_shift _ _ _ (ceenv_shift_dvar _ G n))) in P.
    exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_eval _ _ _ Gt) (ccof_sym _ _ (ccof_var (S n) _ _ Gt)) P).
Qed.

(** * The two [s1ind]s and their closures *)

(** The [s1ind] of the variable at the environment extended by the tube at the point, related
    to the [s1ind] that [s1ind_comt] reads along the tube there. *)
Theorem s1tube_var : cper TT Es Dy (ceval Bv Et (dcomp s delta)) (ceval Tt Es Dy).
Proof.
  pose proof (s1var_rule _ _ _ _ (csv_dsubst zeta _ _ _ _ HCv) (ckanv_dsubst zeta _ _ _ _ KC) _ _ _ _ _
    (s1line_sat phi delta dvar Hs s y) E1 Gt s1tube_sub) as P.
  rewrite s1var_wk_eq in P.
  apply (cper_r_s1ind_beta _ _ _ _ _ _ _ _ _ _ E1 Gt) in P.
  replace (s1ind (ty_dsubst zeta (ty_ren (up_ren S) C)) (tm_dsubst zeta (tm_ren S b)) (tm_dsubst (dup zeta) (tm_ren S l))
    (var 0)) with (tm_dsubst zeta Bv) in P by reflexivity.
  apply (cper_sym _ _ _ _ _ E1) in P.
  apply (cper_csim_r _ _ _ _ _ (ceval Bv Et (dcomp Dy zeta)) _ E1 (creg_eval _ _ _ Gt) (creg_eval _ _ _ E1)
    (csim_dsubst_at zeta _ Et Dy) (csim_refl _)) in P.
  apply (cper_l_eq _ _ _ _ _ _ E1 (creg_eval _ _ _ Gt) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) s1tube_seq)) in P.
  rewrite s1var_subst in P.
  enough (EQ : Tt = s1ind (ty_subst (up (s1line_rest zeta var)) (ty_dsubst zeta C)) (var 2) (papp (var 3) (dvar 0)) tube)
    by (rewrite EQ; exact P).
  cbn [tm_dshift tm_dsubst]; f_equal.
  unfold ty_dshift; rewrite ty_dsubst_ren, ty_dsubst_comp, <- (ty_subst_id (ty_ren _ _)), ty_subst_ren.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

End Point.

(** The motive at the environment extended by the tube at each point where the cofibration
    holds, equal to the type of the instance of [s1var] along the tube there, at one level. *)
Theorem s1tube_teq : exists k, forall s y, Semantics.sat (dcomp s dvar) a ->
  cteq k C (Et s y) (dcomp s delta) TT (Es s) (Dy s y).
Proof.
  destruct (HCv zeta) as (_ & k & Kl); exists k; intros s y Ha.
  pose proof (cereg_shift s _ E0) as E1.
  pose proof (cereg_ccons _ _ (creg_shift (dscons y s) _ Rt) (cereg_shift s _ G)) as Gt.
  pose proof (s1tube_sub s y Ha) as (((R3 & _) & _) & P0).
  pose proof (Kl (Dy s y) (scons tube (s1line_rest zeta var)) (Es s) (scons (var 0) (fun k => var (S k))) (Et s y)
    (s1line_sat phi delta dvar Hs s y) E1 Gt (conj R3 P0)) as K.
  rewrite <- (s1var_ty tube zeta var C) in K.
  rewrite (ty_subst_ext _ (scons (var 0) (fun k => var (S k))) var), ty_subst_id in K
    by (intros [| n]; reflexivity).
  apply (cteq_sym k _ _ _ _ _ _ E1 Gt) in K.
  rewrite <- (ty_dsubst_id TT) in K.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ Gt E1)) in K.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt E1 Gt E1 (ceenv_refl _) (s1tube_seq s y) (ceenv_refl _) (dcomp_id_r _) K).
Qed.

End Tube.
