(** C3's [s1ind] of a variable (NbeS1indVar.v's [s1var]) at a stuck
    composition, related at the later stages along a trivial direction
    to its own instance of [s1var] in the larger context of
    [s1ind_comt]'s environment: the instance at the base
    ([s1self_on_base]), a premise of NbeS1indComEnd.v's [s1v_com_on];
    NbeS1indSelfTube.v gives the other, along the tube. The [s1ind] is
    read there as the instance under NbeS1indSelf.v's [s1self]
    ([s1self_rel]), related to the other instance by NbeS1indRule.v's
    [s1v_rule_sim], the scrutinees related at each later stage by
    [s1vrel] at the pairs of [s1coh_diag].

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indSelf.v, NbeS1indSelfSub.v and NbeS1indRule.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indSelfSub, CartesianCircle.NbeS1indInst,
    CartesianCircle.NbeKanS1Read, CartesianCircle.NbeKanLineCong,
    CartesianCircle.NbeKanLine, CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.NbeSimClo, CartesianCircle.NbeSimS1, CartesianCircle.NbeSubst,
    CartesianCircle.NbePerShiftGlue, CartesianCircle.NbePerExt,
    CartesianCircle.NbeCofinalGlue,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws, CartesianCircle.ContextLaws,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianCircle Require Export NbeS1indSelfSub NbeS1indInst.
From Loquat.CartesianCircle Require Import NbeKanS1Read NbeKanLineCong NbeKanLine NbeKanValidDsubst NbeSimClo
  NbeSimS1 NbeSubst NbePerShiftGlue NbePerExt NbeCofinalGlue SubstLaws SyntaxLaws
  ContextLaws.

(** * The motive in the context of [s1var] *)

(** The motive weakened past the variable and the branches is Kan, as
    NbeS1indCtx.v's [s1v_csv] for validity. *)
Lemma s1v_ckanv phi Gamma C C' : ckanv phi (TS1 :: Gamma) C C' ->
  ckanv phi (TS1 :: s1vctx C Gamma) (ty_ren (up_ren (fun k => 3 + k)) C) (ty_ren (up_ren (fun k => 3 + k)) C').
Proof.
  intros K z D t rho0 t' rho0' G0 G0' Hsat Es; rewrite !ty_dsubst_ren, !ty_subst_ren.
  apply (K z D _ rho0 _ rho0' G0 G0' Hsat); intros s x.
  destruct (Es s x) as ((((Eg & _) & _) & _) & P0); exact (conj Eg P0).
Qed.

Section On.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (HK : csv phi (TS1 :: Gamma) C C)
  (KK : ckanv phi (TS1 :: Gamma) C C) (E : csub_per (s1vctx C Gamma) delta tau rho tau rho).

(** The motive in the context of [s1var], the scrutinee's stage, the
    line's dimensions, the scrutinee and the branches at the stage
    [σ], the environment of [s1ind_comt], the motive at the scrutinee,
    the [s1ind] at a later stage [t], and the instances of [s1var]
    under NbeS1indVar.v's [s1sub] and NbeS1indSelf.v's [s1self]. *)
Local Notation Cr := (ty_ren (up_ren (fun k => 3 + k)) C).
Local Notation Gs := (s1vctx C Gamma).
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval (tau 0) rho delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau (var 2)) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam (papp (var 1) (dvar 0)))) rho delta)).
Local Notation env := (cs1env X wb wl R).
Local Notation A := (ty_subst (scons (tau 0) tau) Cr).
Local Notation c0 t := (comp_shift t (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta)))
  (t in scope function_scope).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation V x z := (tm_subst (s1sub x z tau) (s1var (ty_dsubst z Cr))) (z in scope function_scope).
Local Notation W z := (tm_subst (s1self z tau) (s1var (ty_dsubst z Cr))) (z in scope function_scope).
Local Notation Ty z := (ty_subst (scons (s1self z tau 0) (s1self z tau)) (ty_ren (up_ren (fun k => 3 + k))
  (ty_dsubst z Cr))) (z in scope function_scope).

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; assumption. Qed.

(** * The [s1ind] as an instance *)

(** The type of the instance under [s1self] at a stage that reads the
    later stage [t] of the scrutinee's is the motive at the
    scrutinee. *)
Lemma s1self_teq t z e x y : seq (dcomp e z) (dcomp t d) ->
  cper (Ty z) (cenv_shift t env) e x y <-> cper A (cenv_shift t R) (dcomp t d) x y.
Proof.
  intros Q.
  replace (Ty z) with (ty_subst (s1line_rest z (scons (tau 0) tau)) (ty_dsubst z Cr))
    by (rewrite ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity).
  symmetry; exact (cper_cs1env_rest Cr (scons (tau 0) tau) z _ e _ x y (cereg_shift _ _ E1) Q).
Qed.

(** A relation of the instance under [s1self] is one of the [s1ind] at
    the later stage [t], at the motive at the scrutinee. *)
Lemma s1self_rel t z e c' : seq (dcomp e z) (dcomp t d) ->
  cper (Ty z) (cenv_shift t env) e (ceval (W z) (cenv_shift t env) e) c' ->
  cper A (cenv_shift t R) (dcomp t d) (c0 t) c'.
Proof.
  intros Q P; apply (proj1 (s1self_teq t z e _ _ Q)) in P.
  apply (cper_l_eq _ _ _ (comp_shift t (ceval (tm_subst tau (s1var C)) R d)));
    [apply cereg_shift, GR | apply creg_shift, creg_shift, creg_eval, G
    | apply comp_eq_shift, comp_eq_sym, comp_eq_eval_shift, G |].
  exact (cper_s1self _ _ _ z tau C _ _ _ _ R t e d _ (cereg_shift _ _ GR) E1 GR (proj2 (cper_reg _ _ _ _ _ P)) Q P).
Qed.

(** The scrutinee of the instance at the stage [s] after [t] is
    cofinal up to similarity to the scrutinee at [s ∘ t]. *)
Lemma c1sim_self t z e s : seq (dcomp e z) (dcomp t d) ->
  c1sim (comp_shift (dcomp s t) X) (comp_shift s (ceval (s1self z tau 0) (cenv_shift t env) e)).
Proof.
  intros Q; apply (c1sim_s1rest _ (tau 0) z _ _ _ _ R t e d s GR Q).
  apply c1cof_comp_eq; eapply comp_eq_trans; [apply comp_eq_sym, comp_eq_shift_comp, RX |].
  apply comp_eq_shift, comp_eq_shift, comp_eq_eval_shift, G.
Qed.

(** The scrutinee of the instance is related in the circle to what
    the scrutinee at [t] is related to. *)
Lemma cper_self_scrut t z e D : seq (dcomp e z) (dcomp t d) ->
  cper TS1 (cenv_shift t env) e (comp_shift t X) D ->
  cper TS1 (cenv_shift t env) e (ceval (s1self z tau 0) (cenv_shift t env) e) D.
Proof.
  intros Q P; assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  apply (cper_l_sim _ _ _ (ceval (tau 0) (cenv_shift t R) (dcomp t d))); [exact Et | apply creg_eval, Et
    | apply s1rest_eval_sim, Q |].
  apply (cper_l_eq _ _ _ (comp_shift t X)); [exact Et | apply creg_eval, cereg_shift, GR | | exact P].
  eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_eval_shift, G | apply comp_eq_eval_shift, GR].
Qed.

(** Two computations related in the circle at every stage after [t]
    are related at [t]. *)
Lemma cper_s1_at t e D D' : creg D -> creg D' ->
  (forall s, cs1 (comp_shift (dcomp s t) D) (comp_shift (dcomp s t) D')) ->
  cper TS1 (cenv_shift t env) e (comp_shift t D) (comp_shift t D').
Proof.
  intros Rd Rd' H; split; [apply creg_shift, Rd | split; [apply creg_shift, Rd' |]]; intros s.
  refine (cs1_comp_eq _ _ _ _ _ _ (H s)); apply comp_eq_sym, comp_eq_shift_comp; assumption.
Qed.

Let sat_at t : Instances.sat (dcomp t dvar) (map (csubst d) phi).
Proof. exact (Instances.sat_comp _ t _ (s1var_sat phi delta sigma Hs)). Qed.

Let HCr z : csv (map (csubst z) phi) (TS1 :: dctx z Gs) (ty_dsubst z Cr) (ty_dsubst z Cr).
Proof. exact (csv_dsubst z _ _ _ _ (s1v_csv _ _ _ _ HK)). Qed.

Let KCr z : ckanv (map (csubst z) phi) (TS1 :: dctx z Gs) (ty_dsubst z Cr) (ty_dsubst z Cr).
Proof. exact (ckanv_dsubst z _ _ _ _ (s1v_ckanv _ _ _ _ KK)). Qed.

(** * At the base *)

Variables (r r' : dim).

(** The pairs of [s1coh_diag] at the scrutinee, related in the circle
    and by [s1vrel]. *)
Hypotheses
  (SD : forall s, dsubst s r = dsubst s r' -> cs1 (comp_shift s X) (comp_shift s (chbase X)))
  (ID : forall s, dsubst s r = dsubst s r' -> s1vrel (comp_shift s X) (comp_shift s (chbase X))).

(** Along a trivial direction at the later stage [t], the [s1ind] is
    related to its instance at the base. *)
Theorem s1self_on_base t : dsubst t r = dsubst t r' ->
  cper A (cenv_shift t R) (dcomp t d) (c0 t) (ceval (V (var 0) d) (cenv_shift t env) (dcomp t dvar)).
Proof.
  intros Q; assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  assert (Qd : seq (dcomp (dcomp t dvar) d) (dcomp t d))
    by (intros n; unfold dcomp; apply dsubst_seq; intros m; reflexivity).
  assert (Qs : forall s, dsubst (dcomp s t) r = dsubst (dcomp s t) r')
    by (intros s; rewrite !dsubst_dcomp, Q; reflexivity).
  apply (s1self_rel t d (dcomp t dvar) _ Qd).
  apply (s1v_rule_sim _ _ _ _ (HCr d) (KCr d) _ _ _ _ _ (sat_at t) Et Et).
  - apply (s1self_sub_at phi Gamma C delta sigma tau rho Hs G HK E X RX t), cper_self_scrut; [exact Qd |].
    apply (cper_r_ccof _ _ _ _ (comp_shift t (chbase X))); [exact Et | apply creg_eval, Et
      | apply ccof_sym, (ccof_var 0 _ _ Et) |].
    apply cper_s1_at; [exact RX | exact (proj2 (creg_tube_base _ RX)) |]; intros s; apply SD, Qs.
  - intros s; left; exists (comp_shift (dcomp s t) X), (comp_shift (dcomp s t) (chbase X)).
    split; [apply ID, Qs | split; [apply c1sim_self, Qd |]].
    apply (c1sim_cof _ (comp_shift s (comp_shift t (chbase X))));
      [apply c1cof_comp_eq, comp_eq_sym, comp_eq_shift_comp, (proj2 (creg_tube_base _ RX)) |].
    apply (c1sim_cof _ _ _ (ccof_c1cof _ _ (ccof_shift s _ _ (ccof_sym _ _ (ccof_var 0 _ (dcomp t dvar) Et))))),
      c1sim_refl, creg_shift, creg_eval, Et.
Qed.

End On.
