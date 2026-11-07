(** The model's part of gluing C4's [s1ind] at the base of a stuck composition in the circle
    (part (n4d7b3d2b1) of C4's Norm, docs/plans/c4-norm.md): the [s1ind] of the variable with
    the rule weakened, read at the environment extended by the scrutinee's base, as
    GluingS1indIh.v's motive reads it, related at the motive to the [s1ind] that
    [s1ind_comt] (NbeHcomS1ind.v) reads at the base, at the type of NbeS1indVar.v's [s1var]
    there ([s1base_var]), and the two closures equal ([s1base_teq]). Both come from
    NbeS1indSub.v's substitution at the base, related to itself, with its right side moved to
    the terms its entries evaluate ([s1base_sub], by [csub_per_r_move]): [s1var_rule] relates
    the two instances of [s1var], the right one the [s1ind] of the variable with its branch
    at [loop] a redex ([s1var_wk_eq], NbeS1indBeta.v), and the motive's validity relates the
    two closures.

    Source: Written here, after C4's NbeS1indTermInst.v ([s1t_sub_base], [s1t_inst_base]),
    which moves the other side to terms read past the four entries of [s1ind_comt]'s
    environment; here to terms read past one entry, the scrutinee's base.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indComPrem.
From Loquat.CartesianUniverses Require Import NbeFundamentalEnv NbeKanLeftSubst NbeKanLineCong NbeSbS1 Typing.

(** * Moving the right side of related substitutions *)

(** Related substitutions stay related when each entry of the right side is replaced by one
    that every relation at the left environment holds of whenever it holds of the entry. *)
Lemma csub_per_r_move Gamma delta tau rho tau' rho' tau'' rho'' :
  (forall n Y c, cper Y rho delta c (ceval (tau' n) rho' delta) -> cper Y rho delta c (ceval (tau'' n) rho'' delta)) ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau rho tau'' rho''.
Proof.
  intros H; revert tau tau' tau'' H; induction Gamma as [| A Gamma IH]; intros tau tau' tau'' H Hp; [exact I |].
  destruct Hp as (H1 & H2); split; [| exact (H 0 _ _ H2)].
  exact (IH (stl tau) (stl tau') (stl tau'') (fun n => H (S n)) H1).
Qed.

(** * [s1var] under terms read past one entry *)

(** [s1var] under a substitution of its branches by terms read past one entry is the [s1ind]
    of the variable with the rule weakened, at a stage, its branch at [loop] a redex. *)
Lemma s1var_wk_eq z C b l :
  tm_subst (scons (var 0) (scons (tm_dsubst z (tm_ren S (plam l))) (scons (tm_dsubst z (tm_ren S b))
    (fun k => var (S k))))) (s1var (ty_dsubst z C)) =
  s1ind (ty_dsubst z (ty_ren (up_ren S) C)) (tm_dsubst z (tm_ren S b))
    (papp (tm_dshift (plam (tm_dsubst (dup z) (tm_ren S l)))) (dvar 0)) (var 0).
Proof.
  unfold s1var; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren, ty_dsubst_ren, <- (ty_subst_id (ty_ren _ _)), ty_subst_ren.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

Section Base.

Variables (phi : list cof) (Gamma : list ty) (delta : stage) (rho : cenv) (C : ty) (b l : tm)
  (X : comp) (r : dim) (a : cof).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta var rho var rho)
  (HC : wf_ty phi (TS1 :: Gamma) C) (Hb : has_ty phi Gamma b (ty_subst1 tbase C))
  (Hp : has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b))
  (RX : creg X) (PS : s1parts X r a (chtube X) (chbase X) a).

(** As in GluingS1indCom.v: the base's stage, the branches and the environment of
    [s1ind_comt], the type of the instance of [s1var] at the base and the [s1ind] there; the
    environment extended by the base, the [s1ind] of the variable with the rule weakened, and
    the substitution of [s1var] that gives it, its branch at [loop] a redex. *)
Local Notation d := (dcomp dvar delta).
Local Notation wb := (comp_shift dvar (ceval b rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation TB := (ty_subst (scons (var 0) (s1sub (var 0) d var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst d C))).
Local Notation Bt := (s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C)) (var 2) (papp (var 3) (dvar 0)) (var 0)).
Local Notation E0 := (ccons (chbase X) rho).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b) (tm_ren S l) (var 0)).
Local Notation tauR := (scons (var 0) (scons (tm_dsubst d (tm_ren S (plam l)))
  (scons (tm_dsubst d (tm_ren S b)) (fun k => var (S k))))).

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
Let E1 : cereg env := cereg_cs1env _ _ _ _ RX Rb Rl (cereg_shift _ _ G).
Let G0 : cereg E0 := cereg_ccons _ _ Ru G.

(** * The substitution at the base, its right side moved to the terms *)

(** A branch of [s1ind_comt]'s environment, on the right of a relation, is the branch's term
    read past the base. *)
Lemma s1base_r_term Y c u : cper Y env dvar c (comp_shift dvar (ceval u rho delta)) ->
  cper Y env dvar c (ceval (tm_dsubst d (tm_ren S u)) E0 dvar).
Proof.
  intros P.
  apply (cper_r_eq _ _ _ _ _ _ E1 (creg_eval _ _ _ (cereg_shift _ _ G)) (comp_eq_shift_eval _ _ _ _ G)) in P.
  apply (cper_r_eq _ _ _ _ _ (ceval u rho (dcomp dvar d)) E1 (creg_eval _ _ _ G)
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (seq_sym _ _ (dcomp_id_l _)))) in P.
  apply (cper_r_sim _ _ _ _ _ _ E1 (creg_eval _ _ _ G0) (csim_ren_cons _ _ _ _)) in P.
  exact (cper_r_sim _ _ _ _ _ _ E1 (creg_eval _ _ _ G0) (csim_dsubst_at d _ E0 dvar) P).
Qed.

(** NbeS1indSub.v's substitution at the base, related to itself, with its right side moved to
    the terms its entries evaluate, read past the base. *)
Theorem s1base_sub :
  csub_per (s1vctx (ty_dsubst d C) (dctx d Gamma)) dvar (s1sub (var 0) d var) env tauR E0.
Proof.
  pose proof (s1v_sub_base phi Gamma delta dvar var var rho rho Hs G G E C b b l l HCv Hbs Hps X (chtube X) (chbase X)
    r a a RX Rt Ru PS) as H.
  rewrite !tm_subst_id in H.
  refine (csub_per_r_move _ _ _ _ _ _ _ _ _ H).
  intros [| [| [| n]]] Y c P; cbn [s1sub scons] in P |- *.
  - apply (cper_r_ccof _ _ _ _ _ _ E1 Ru (ccof_var 0 _ _ E1)) in P.
    exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_eval _ _ _ G0) (ccof_sym _ _ (ccof_var 0 _ _ G0)) P).
  - apply s1base_r_term; exact (cper_r_ccof _ _ _ _ _ _ E1 Rl (ccof_var 3 _ _ E1) P).
  - apply s1base_r_term; exact (cper_r_ccof _ _ _ _ _ _ E1 Rb (ccof_var 2 _ _ E1) P).
  - unfold s1line_rest in P; cbn [tm_dsubst tm_ren] in P.
    apply (cper_r_ccof _ _ _ _ _ _ E1 (cereg_shift _ _ G n) (ccof_var (4 + n) _ _ E1)) in P.
    apply (cper_r_eq _ _ _ _ _ _ E1 (G n) (ceenv_shift_dvar _ G n)) in P.
    exact (cper_r_ccof _ _ _ _ _ _ E1 (creg_eval _ _ _ G0) (ccof_sym _ _ (ccof_var (S n) _ _ G0)) P).
Qed.

(** * The two [s1ind]s and their closures *)

(** The [s1ind] of the variable at the environment extended by the base, related to the
    [s1ind] that [s1ind_comt] reads at the base. *)
Theorem s1base_var : cper TB env dvar (ceval Bv E0 d) (ceval Bt env dvar).
Proof.
  pose proof (s1var_rule _ _ _ _ (csv_dsubst d _ _ _ _ HCv) (ckanv_dsubst d _ _ _ _ KC) _ _ _ _ _
    (s1var_sat phi delta dvar Hs) E1 G0 s1base_sub) as P.
  rewrite s1var_wk_eq in P.
  apply (cper_r_s1ind_beta _ _ _ _ _ _ _ _ _ _ E1 G0) in P.
  replace (s1ind (ty_dsubst d (ty_ren (up_ren S) C)) (tm_dsubst d (tm_ren S b)) (tm_dsubst (dup d) (tm_ren S l))
    (var 0)) with (tm_dsubst d Bv) in P by reflexivity.
  apply (cper_sym _ _ _ _ _ E1) in P.
  apply (cper_csim_r _ _ _ _ _ (ceval Bv E0 (dcomp dvar d)) _ E1 (creg_eval _ _ _ G0) (creg_eval _ _ _ E1)
    (csim_dsubst_at d _ E0 dvar) (csim_refl _)) in P.
  apply (cper_l_eq _ _ _ _ _ _ E1 (creg_eval _ _ _ G0) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_l _))) in P.
  rewrite s1var_subst in P.
  replace (ty_subst (up (s1line_rest d var)) (ty_dsubst d C))
    with (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C)) in P; [exact P |].
  rewrite <- (ty_subst_id (ty_ren _ _)), ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** The motive at the environment extended by the base, equal to the type of the instance of
    [s1var] at the base. *)
Theorem s1base_teq : exists k, cteq k C E0 d TB env dvar.
Proof.
  pose proof s1base_sub as (((R3 & _) & _) & P0).
  destruct (HCv d) as (_ & k & Kl); exists k.
  pose proof (Kl dvar (scons (var 0) (s1line_rest d var)) env (scons (var 0) (fun k => var (S k))) E0
    (s1var_sat phi delta dvar Hs) E1 G0 (conj R3 P0)) as K.
  rewrite <- (s1var_ty (var 0) d var C) in K.
  rewrite (ty_subst_ext _ (scons (var 0) (fun k => var (S k))) var), ty_subst_id in K
    by (intros [| n]; reflexivity).
  apply (cteq_sym k _ _ _ _ _ _ E1 G0) in K.
  rewrite <- (ty_dsubst_id TB) in K.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G0 E1)) in K.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 E1 G0 E1 (ceenv_refl _) (dcomp_id_l _) (ceenv_refl _) (dcomp_id_l _) K).
Qed.

End Base.
