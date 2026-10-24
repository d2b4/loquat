(** The rule of [s1ind] in C3's completeness model at one stage where
    both scrutinees read [loop] at the dimension variable [j] from then
    on, as [cs1] asks of a reading of [loop] (NbePerS1.v's [cs1stab]):
    at a later stage that keeps [j] a variable each [s1ind] reads its
    branch at [loop] applied there, and at one that sends [j] to an
    endpoint, its branch at [base]. Each [s1ind] is glued to the left
    branch at [loop] applied at [j], which is related at the motive's
    instance by the branch's premise at the motive shifted past a
    fresh dimension, and at an endpoint to the branch at [base] by the
    boundary premises of [T_s1ind]. The readings of [s1ind] at [loop]
    are NbeNeS1ind.v's.

    Source: Written here, after C3's NbeSemS1indStage.v, whose case at
    [base] it restates at [loop], with the motive under [loop] as in
    C3's NbeSemS1indNe.v and the endpoints of a path abstraction as in
    C3's NbeSemPathLam.v; the rules [T_s1ind] and [E_s1ind] of C3's
    Typing.v, after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10
    (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianCircle.NbeSemS1indNe,
    CartesianCircle.NbeSemS1, CartesianCircle.NbePlam,
    CartesianCircle.NbeKanFiber, CartesianCircle.NbeSemPath, CartesianCircle.Induction,
    CartesianCircle.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeSemS1indNe.
From Loquat.CartesianCircle Require Import SubstLaws Induction NbeSemS1 NbePlam NbeKanFiber
  NbeSemPath.
Import ListNotations.

(** * A scrutinee reading [loop] at every later stage *)

(** A computation that reads [loop] at [j] from the stage [σ] on reads
    it so as [cs1] asks, and two such are related at the circle. *)
Lemma cs1stab_loop_at Y j : creg Y -> (forall s, crnf (comp_shift s Y) (s1nf (s j))) ->
  forall s, cs1stab (comp_shift s Y) (s1nf (s j)).
Proof.
  intros R H s _ s'.
  replace (s1act s' (s1nf (s j))) with (s1nf (dcomp s' s j))
    by (unfold dcomp; destruct (s j); reflexivity).
  exact (crnf_comp_eq _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s' s _ R)) (H _)).
Qed.

Lemma cper_loop_at rho0 delta0 Y Z j : creg Y -> creg Z ->
  (forall s, crnf (comp_shift s Y) (s1nf (s j))) -> (forall s, crnf (comp_shift s Z) (s1nf (s j))) ->
  cper TS1 rho0 delta0 Y Z.
Proof.
  intros RY RZ HY HZ; apply cper_s1_nf; [exact RY | exact RZ |]; intros s; exists (s1nf (s j)).
  split; [apply HY | split; [apply HZ | split; apply cs1stab_loop_at; assumption]].
Qed.

(** * The rule at a stage *)

Section S1ind.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (b b' l l' x x' : tm).
Hypotheses (HC : csem_ty_eq phi (TS1 :: Gamma) C C')
  (HCd : csem_wf_ty (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C))
  (Hb : csem_tm_eq phi Gamma b b' (ty_subst1 tbase C))
  (Hl : csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l'
          (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Hl0 : csem_tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (Hl1 : csem_tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C))
  (Hx : csem_tm_eq phi Gamma x x' TS1).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau x) tau) C).
Local Notation X := (ceval (tm_subst tau x) rho delta).
Local Notation X' := (ceval (tm_subst tau' x') rho' delta).
Local Notation W := (ceval (plam (tm_subst (dlift tau) l)) rho delta).
Local Notation W' := (ceval (plam (tm_subst (dlift tau') l')) rho' delta).
Local Notation c := (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l)
                              (tm_subst tau x)) rho delta).
Local Notation c' := (ceval (s1ind (ty_subst (up tau') C') (tm_subst tau' b')
                               (tm_subst (dlift tau') l') (tm_subst tau' x')) rho' delta).

(** Where the scrutinee reads [loop] at [j] from the stage [σ] on, the
    branches at [loop] applied at [j] are related there at the motive's
    instance: by the branches' premise at [j], at the motive shifted
    past it under [loop] at the fresh dimension. *)
Lemma s1ind_loop_line sigma j : (forall s, crnf (comp_shift s (comp_shift sigma X)) (s1nf (s j))) ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta)
    (cpapp (comp_shift sigma W) (dvar j)) (cpapp (comp_shift sigma W') (dvar j)).
Proof.
  intros Hc.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (s1ind_scrut_at _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E sigma) as (Hy & _).
  pose proof (Instances.sat_shift _ (dvar j) _ Hs1) as HsE.
  pose proof (proj2 Hl _ _ _ _ _ HsE G1 G1' (csub_per_dlift _ _ _ _ _ _ (dvar j) G1 G1' E1)) as P.
  rewrite ty_subst_subst1, ty_subst1_up in P; cbn [tm_subst] in P.
  set (Lx := ceval (tloop (dvar 0)) (cenv_shift sigma rho) (dscons (dvar j) (dcomp sigma delta))).
  pose proof (cper_loop (dvar 0) (dvar 0) _ _ (dscons (dvar j) (dcomp sigma delta)) G1 G1 eq_refl) as Hv.
  pose proof (csem_motive _ _ TS1 _ _ _ _ _ _ _ _ _ HCd HsE G1 G1
    (csub_per_dlift _ _ _ _ _ _ (dvar j) G1 G1 E1l) Hv) as Tm.
  apply (cper_teq _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ Tm)) in P.
  rewrite (ty_subst_ext _ _ _ (up_dlift tau)), ty_subst_dshift in P.
  assert (Gx : cereg (ccons Lx (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_eval, G1 | exact G1]).
  apply (proj1 (cper_dshift _ _ (dcomp sigma delta) (dvar j) _ _ Gx)) in P.
  apply (cper_plam_line _ _ _ _ _ _ _ _ sigma (dvar j) Gx G G') in P.
  refine (proj1 (cper_teq _ _ _ _ _ _ _ _ _) P).
  apply (csem_motive phi Gamma TS1 C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l).
  refine (cper_trans TS1 _ _ TS1 (cenv_shift sigma rho) (dcomp sigma delta) _ _ _ I _ Hy).
  refine (cper_loop_at _ _ _ _ j (creg_eval _ _ _ G1) (creg_shift _ _ (creg_eval _ _ _ G)) _ Hc).
  intros s; exact (proj1 (cs1_loop_at Lx (dvar j) (fun m s => eq_refl) s)).
Qed.

(** Where the scrutinee reads [base] from the stage [σ] on, the branch
    at [base] is related there to the branch at [loop] applied at an
    endpoint, by the boundary premise there. *)
Lemma s1ind_loop_end sigma e : e = d0 \/ e = d1 ->
  (forall s, crnf (comp_shift s (comp_shift sigma X)) tbase) ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau b) rho delta)) (cpapp (comp_shift sigma W) e).
Proof.
  intros He Hc.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (s1ind_scrut_at _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E sigma) as (_ & TA).
  assert (Hle : csem_tm_eq phi Gamma (tm_dsubst1 e l) b (ty_subst1 tbase C))
    by (destruct He as [-> | ->]; assumption).
  pose proof (proj2 Hle _ _ _ _ _ Hs1 G1 G1 E1l) as P.
  rewrite ty_subst_subst1, ty_subst1_up in P; cbn [tm_subst] in P.
  apply (cper_teq _ _ _ _ _ _ _ _ (s1ind_motive_base _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E sigma Hc)) in P.
  apply (cper_sym _ _ _ _ _ _ _ _ TA) in P.
  rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P.
  refine (cper_l_eq _ _ _ _ _ _ G1 (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G)) _).
  refine (cper_r_eq _ _ _ _ _ _ G1 (creg_papp _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))) _).
  refine (cper_r_ccof _ _ _ _ _ _ G1 (creg_papp _ _ (creg_eval _ _ _ G1))
    (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G1)) _).
  refine (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1)
    (comp_eq_eval _ _ _ (dcomp (dcomp sigma delta) (dscons e dvar)) _ (ceenv_refl _) _) _);
    [destruct He as [-> | ->]; intros [| n]; reflexivity |].
  exact (cper_csim_r _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
    (csim_refl _) (fun m => eval_dsubst_sim m _ _ _ _) P).
Qed.

(** At a later stage [s] that sends [j] to an endpoint, both branches
    at [base] are related to the left branch at [loop] applied at [j]. *)
Lemma s1ind_loop_base sigma j s : (forall s, crnf (comp_shift s (comp_shift sigma X)) (s1nf (s j))) ->
  s1nf (s j) = tbase ->
  cper A (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
    (comp_shift (dcomp s sigma) (ceval (tm_subst tau b) rho delta))
    (comp_shift s (cpapp (comp_shift sigma W) (dvar j))) /\
  cper A (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
    (comp_shift (dcomp s sigma) (ceval (tm_subst tau' b') rho' delta))
    (comp_shift s (cpapp (comp_shift sigma W) (dvar j))).
Proof.
  intros Hc Hj.
  assert (He : s j = d0 \/ s j = d1) by (destruct (s j); [left | right | discriminate]; reflexivity).
  pose proof (creg_eval (tm_subst tau x) _ delta G) as RX.
  assert (Hcb : forall s', crnf (comp_shift s' (comp_shift (dcomp s sigma) X)) tbase).
  { intros s'; pose proof (cs1stab_loop_at _ j (creg_shift _ _ RX) Hc s) as St; rewrite Hj in St.
    apply (crnf_comp_eq _ _ _ (comp_eq_shift s' _ _ (comp_eq_shift_comp s sigma _ RX))).
    exact (St (or_introl eq_refl) s'). }
  destruct (s1ind_scrut_at _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E (dcomp s sigma)) as (_ & TA).
  pose proof (s1ind_loop_end _ _ He Hcb) as P1.
  pose proof (cper_trans _ _ _ _ _ _ _ _ _ TA (cper_sym _ _ _ _ _ _ _ _ TA
    (s1ind_base_at _ _ _ _ _ _ _ _ HC Hb Hx _ _ _ _ _ Hs G G' E _ Hcb)) P1) as P2.
  assert (GW : creg W) by (apply creg_eval, G).
  assert (Q : comp_eq (cpapp (comp_shift (dcomp s sigma) W) (s j))
                (comp_shift s (cpapp (comp_shift sigma W) (dvar j))))
    by (apply comp_eq_papp_shift; [exact GW | reflexivity]).
  assert (Gs : cereg (cenv_shift s (cenv_shift sigma rho))) by (apply cereg_shift, cereg_shift, G).
  assert (Gd : cereg (cenv_shift (dcomp s sigma) rho)) by (apply cereg_shift, G).
  assert (Ee : ceenv (cenv_shift (dcomp s sigma) rho) (cenv_shift s (cenv_shift sigma rho)))
    by (apply ceenv_sym, ceenv_shift_comp, G).
  assert (RD : creg (comp_shift s (cpapp (comp_shift sigma W) (dvar j))))
    by (apply creg_shift, creg_papp, creg_shift, GW).
  split; [refine (cper_ext _ _ _ _ _ _ _ _ _ Gd Gs Ee (dcomp_assoc _ _ _) (comp_eq_refl _) Q _ RD P1)
         | refine (cper_ext _ _ _ _ _ _ _ _ _ Gd Gs Ee (dcomp_assoc _ _ _) (comp_eq_refl _) Q _ RD P2)];
    apply creg_shift, creg_eval; assumption.
Qed.

(** Where both scrutinees read [loop] at [j] from the stage [σ] on,
    the [s1ind]s are related there: each is glued to the left branch at
    [loop] applied at [j]. *)
Lemma s1ind_stage_loop sigma j :
  (forall s, crnf (comp_shift s (comp_shift sigma X)) (s1nf (s j))) ->
  (forall s, crnf (comp_shift s (comp_shift sigma X')) (s1nf (s j))) ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros Hc Hc'.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (_ & G1 & _).
  destruct (s1ind_scrut_at _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E sigma) as (_ & TA).
  pose proof (s1ind_loop_line sigma j Hc) as P.
  pose proof (cper_refl _ _ _ _ _ _ _ _ TA P) as HD.
  assert (Hv : forall w, creg w ->
    cper A (cenv_shift sigma rho) (dcomp sigma delta) (cpapp (comp_shift sigma w) (dvar j))
      (cpapp (comp_shift sigma W) (dvar j)) ->
    forall s k, s j = dvar k ->
    cper A (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
      (cpapp (comp_shift (dcomp s sigma) w) (dvar k))
      (comp_shift s (cpapp (comp_shift sigma W) (dvar j)))).
  { intros w Rw Pw s k Ej.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G1) (creg_papp _ _ (creg_shift _ _ Rw))
      (comp_eq_sym _ _ (comp_eq_papp_shift _ _ _ _ _ Rw _)) (cper_shift _ _ _ _ _ s G1 Pw)).
    cbn; exact Ej. }
  pose proof (cper_s1ind_shift_loop _ _ _ (ty_subst (up tau) C) (tm_subst tau b)
    (tm_subst (dlift tau) l) (tm_subst tau x) _ _ _ j _ G1 TA G HD Hc
    (Hv _ (creg_eval _ _ _ G) HD) (fun s Hj => proj1 (s1ind_loop_base sigma j s Hc Hj))) as L.
  pose proof (cper_s1ind_shift_loop _ _ _ (ty_subst (up tau') C') (tm_subst tau' b')
    (tm_subst (dlift tau') l') (tm_subst tau' x') _ _ _ j _ G1 TA G' HD Hc'
    (Hv _ (creg_eval _ _ _ G') (cper_sym _ _ _ _ _ _ _ _ TA P))
    (fun s Hj => proj2 (s1ind_loop_base sigma j s Hc Hj))) as R.
  exact (cper_trans _ _ _ _ _ _ _ _ _ TA L (cper_sym _ _ _ _ _ _ _ _ TA R)).
Qed.

End S1ind.
