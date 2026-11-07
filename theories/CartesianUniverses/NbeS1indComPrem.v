(** The premises of the composition that C4's [s1ind_comt] (NbeHcomS1ind.v) reads at a stuck
    composition in the circle, in the completeness model, the scrutinee against itself: its
    line equal to itself at every point, its base related to itself at the source, its tube
    where the cofibration holds, and the tube at the source against the base
    ([s1ind_comt_prem]), as the Kan predicate's premises ([ckan_prem], NbeKan.v) ask. The
    instances of [s1var] at the base, along the tube and at the source are related by
    NbeS1indVarRule.v's [s1var_rule] at NbeS1indSub.v's substitutions, and NbeS1indCom.v's
    parts move them to the line; the motive's [csv] and [ckanv] and the branches' semantic
    judgments come from the fundamental lemma. The model's part of gluing's premises
    ([gcom_prem]'s [gp_model]) at [s1ind_comt]. Part (n4d7b3c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after C4's NbeS1indCom.v and NbeS1indTermInst.v, which relate two
    sides of [s1ind_comt]; here one side stands on both, with [s1var_rule] in place of their
    hypotheses.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indCom.
From Loquat.CartesianUniverses Require Import NbeFundamentalEnv Typing NbeSbS1 NbeKanLineCong.
Import ListNotations.

Section Prem.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (rho : cenv) (C : ty) (b l : tm)
  (X : comp) (r r' : dim) (a : cof).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta var rho var rho)
  (HC : wf_ty phi (TS1 :: Gamma) C) (Hb : has_ty phi Gamma b (ty_subst1 tbase C))
  (Hp : has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b))
  (RX : creg X) (PS : s1parts X r a (chtube X) (chbase X) a).

Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst var b) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst var (plam l)) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation Cr := (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up var) C))).
Local Notation L := (ty_subst1 F (ty_dshift Cr)).
Local Notation Tt := (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) tube).
Local Notation Bt := (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)).

Let HV : cv_ty phi (TS1 :: Gamma) C := proj1 (proj2 cfundamental) _ _ _ HC.
Let HCv : csv phi (TS1 :: Gamma) C C := ckv_csv _ _ _ _ (proj1 HV).
Let KC : ckanv phi (TS1 :: Gamma) C C := ckanv_of_ckv _ _ _ _ (proj1 HV).
Let HG : csem_ctx phi Gamma := proj1 (proj1 (csv_id _ _ _ _ HCv)).
Let Hbs : csem_tm_eq phi Gamma b b (s1vbase C) := csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Hb).
Let Hps : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b) :=
  csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Hp).
Let Rt : creg (chtube X) := proj1 (creg_tube_base _ RX).
Let Ru : creg (chbase X) := proj2 (creg_tube_base _ RX).
Let Rb : creg wb := creg_shift _ _ (creg_eval _ _ _ G).
Let Rl : creg wl := creg_shift _ _ (creg_eval _ _ _ G).
Let E1 : cereg env := cereg_cs1env _ _ _ _ RX Rb Rl (cereg_shift _ _ G).

(** The model's premises of [s1ind_comt]'s composition, the scrutinee against itself. *)
Theorem s1ind_comt_prem : exists k, forall j, k <= j -> ckan_prem j L L env env dvar r r r' r' a a Tt Tt Bt Bt.
Proof.
  pose proof (s1var_rule _ _ _ _ (csv_dsubst d _ _ _ _ HCv) (ckanv_dsubst d _ _ _ _ KC) _ _ _ _ _
    (s1var_sat phi delta sigma Hs) E1 E1
    (s1v_sub_base phi Gamma delta sigma var var rho rho Hs G G E C b b l l HCv Hbs Hps X (chtube X) (chbase X) r a a
       RX Rt Ru PS)) as HB.
  pose proof (fun s y Ha => s1var_rule _ _ _ _ (csv_dsubst zeta _ _ _ _ HCv) (ckanv_dsubst zeta _ _ _ _ KC) _ _ _ _ _
    (NbeS1indLine.s1line_sat phi delta sigma Hs s y) (cereg_shift _ _ E1) (cereg_shift _ _ E1)
    (s1v_sub_tube phi Gamma delta sigma var var rho rho Hs G G E C b b l l HCv Hbs Hps X (chtube X) (chbase X) r a a
       RX Rt Ru PS s y Ha)) as HT.
  (* The tube at the source against the base, as NbeS1indTermInst.v's [s1t_inst_src]. *)
  assert (HTB : forall s, Semantics.sat (dcomp s dvar) a ->
    cper (ty_subst (scons tube (s1sub tube zeta var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta C)))
      (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
      (ceval (tm_subst (s1sub tube zeta var) (s1var (ty_dsubst zeta C))) (cenv_shift s env)
        (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
      (ceval (tm_subst (s1sub (var 0) zeta var) (s1var (ty_dsubst zeta C))) (cenv_shift s env)
        (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))).
  { intros s Ha.
    pose proof (csv_dsubst zeta _ _ _ _ HCv) as HCz.
    pose proof (csv_wf_l _ _ _ _ HCz) as HCzz.
    assert (KCz : ckanv (map (csubst zeta) phi) (map (ty_dsubst zeta) (TS1 :: Gamma)) (ty_dsubst zeta C)
      (ty_dsubst zeta C))
      by exact (ckanv_trans _ _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC)
        (ckanv_sym _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC))).
    pose proof (NbeS1indLine.s1line_sat phi delta sigma Hs s (dsubst (dcomp s dvar) r)) as Hq.
    exact (s1var_rule _ _ _ _ HCzz KCz _ _ _ _ _ Hq (cereg_shift _ _ E1) (cereg_shift _ _ E1)
      (s1v_sub_src phi Gamma delta sigma var var rho rho Hs G G E C b b l l HCv Hbs Hps X (chtube X) (chbase X)
        r a a RX Rt Ru PS s Ha
        (csem_ctx_csctx _ _ _ (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HCzz) (csv_dshift _ _ _ _ HCzz)) Hq))). }
  destruct (s1line_teq phi Gamma delta sigma var var rho rho HG Hs G G E X (chtube X) (chbase X) wb wb wl wl
    RX Rt Ru Rb Rb Rl Rl r a a PS C C HCv) as (k & HL).
  exists k; intros j Hj.
  rewrite (s1var_base C d var), (s1var_tube C d var).
  split; [reflexivity | split; [reflexivity | split; [intros s; reflexivity | split]]].
  { intros s x; exact (cteq_cumu _ _ _ _ _ _ _ _ Hj (HL s x)). }
  split; [| split].
  - exact (s1v_com_base phi Gamma delta sigma var var rho rho HG Hs G G E C C HCv X (chtube X) (chbase X)
      wb wb wl wl RX Rt Ru Rb Rb Rl Rl r a a PS HB).
  - intros s x Ha; exact (s1v_com_tube phi Gamma delta sigma var var rho rho HG Hs G G E C C HCv X (chtube X)
      (chbase X) wb wb wl wl RX Rt Ru Rb Rb Rl Rl r a a PS HT s x Ha).
  - intros s Ha; exact (s1v_com_src phi Gamma delta sigma var var rho rho HG Hs G G E C C HCv X (chtube X)
      (chbase X) wb wb wl wl RX Rt Ru Rb Rb Rl Rl r a a PS HTB s Ha).
Qed.

End Prem.

(** * The premises as [s1ind_comt] reads them *)

(** With the motive and the branches as a stuck [s1ind] reads them (NbeHcomS1ind.v's
    [ceval_s1ind_hcom]): under the branches' evaluations, at the motive at the scrutinee's
    stage. *)
Corollary s1ind_comt_prem_at phi Gamma delta sigma rho C b l X r r' a :
  Instances.sat delta phi -> cereg rho -> csub_per Gamma delta var rho var rho ->
  wf_ty phi (TS1 :: Gamma) C -> has_ty phi Gamma b (ty_subst1 tbase C) ->
  has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b) ->
  creg X -> s1parts X r a (chtube X) (chbase X) a ->
  let Cr := ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst (dcomp sigma delta) C) in
  let env := cs1env X (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval (plam l) rho delta))
    (cenv_shift sigma rho) in
  exists k, forall j, k <= j ->
  ckan_prem j (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift Cr))
    (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift Cr)) env env dvar r r r' r' a a
    (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) (papp (var 1) (dvar 0)))
    (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) (papp (var 1) (dvar 0)))
    (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)) (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)).
Proof.
  intros Hs G E HC Hb Hp RX PS Cr env.
  pose proof (s1ind_comt_prem phi Gamma delta sigma rho C b l X r r' a Hs G E HC Hb Hp RX PS) as H.
  rewrite ty_subst_up_var, !tm_subst_id in H; exact H.
Qed.

(** * Examples *)

(** At the constant motive [TS1], the base of the premises is the [s1ind] of the variable
    [0] into the circle. *)
Example s1ind_comt_base_const sigma delta :
  s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst (dcomp sigma delta) TS1)) (var 2)
    (papp (var 3) (dvar 0)) (var 0) = s1ind TS1 (var 2) (papp (var 3) (dvar 0)) (var 0).
Proof. reflexivity. Qed.
