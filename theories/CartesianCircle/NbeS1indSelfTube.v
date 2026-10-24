(** C3's [s1ind] of a variable (NbeS1indVar.v's [s1var]) at a stuck
    composition, related at the later stages where the composition's
    cofibration holds to its own instance of [s1var] along the tube at
    the target, in the larger context of [s1ind_comt]'s environment
    ([s1self_on_tube]): the premise of NbeS1indComEnd.v's
    [s1v_com_on] beside NbeS1indSelfOn.v's [s1self_on_base]. As there,
    the [s1ind] is read as the instance under NbeS1indSelf.v's
    [s1self], related to the other instance by NbeS1indRule.v's
    [s1v_rule_sim], the scrutinees related by [s1vrel] at the pairs of
    [s1coh_tube]. At a later stage where the direction becomes
    trivial, that pair no longer applies, and the relation goes
    through the instance at the base and the tube at the source
    ([s1self_tube_diag]).

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indSelfOn.v and NbeS1indInst.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indSelfOn, CartesianCircle.NbeKanS1Read,
    CartesianCircle.NbeKanLineCong, CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.NbeSimS1, CartesianCircle.NbeS1Laws, CartesianCircle.NbeS1Order,
    CartesianCircle.NbeSubst, CartesianCircle.NbePerShiftGlue, CartesianCircle.NbePerShift,
    CartesianCircle.NbePerExt, CartesianCircle.NbeFillS1, CartesianCircle.NbeKanFill,
    CartesianCircle.NbeCtx, CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws, CartesianInterval.Semantics, CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Unify.
From Loquat.CartesianCircle Require Export NbeS1indSelfOn.
From Loquat.CartesianCircle Require Import NbeKanS1Read NbeKanLineCong NbeKanValidDsubst NbeSimS1 NbeS1Laws
  NbeS1Order NbeSubst NbePerShiftGlue NbePerShift NbePerExt NbeFillS1 NbeKanFill NbeCtx SubstLaws SyntaxLaws
  ContextLaws.

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (HK : csv phi (TS1 :: Gamma) C C)
  (KK : ckanv phi (TS1 :: Gamma) C C) (E : csub_per (s1vctx C Gamma) delta tau rho tau rho).

(** As in NbeS1indSelfOn.v. *)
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

Let HCr z : csv (map (csubst z) phi) (TS1 :: dctx z Gs) (ty_dsubst z Cr) (ty_dsubst z Cr).
Proof. exact (csv_dsubst z _ _ _ _ (s1v_csv _ _ _ _ HK)). Qed.

Let KCr z : ckanv (map (csubst z) phi) (TS1 :: dctx z Gs) (ty_dsubst z Cr) (ty_dsubst z Cr).
Proof. exact (ckanv_dsubst z _ _ _ _ (s1v_ckanv _ _ _ _ KK)). Qed.

Variables (r r' : dim) (a : cof).

(** The pairs of [s1coh_diag] at the scrutinee, as in
    NbeS1indSelfOn.v. *)
Hypotheses
  (SD : forall s, dsubst s r = dsubst s r' -> cs1 (comp_shift s X) (comp_shift s (chbase X)))
  (ID : forall s, dsubst s r = dsubst s r' -> s1vrel (comp_shift s X) (comp_shift s (chbase X))).

(** * Along the tube at the target *)

(** The pairs of [s1coh_tube] at the scrutinee, related in the circle
    and by [s1vrel]; the tube at the source related in the circle to
    the base; and the instance along the tube at the source related
    to the instance at the base, as NbeS1indInst.v's [s1v_inst_src]
    relates them. *)
Hypotheses
  (ST : forall s, dsubst s r <> dsubst s r' -> Semantics.sat s a ->
     cs1 (comp_shift s X) (comp_shift (dscons (dsubst s r') s) (chtube X)))
  (IT : forall s, dsubst s r <> dsubst s r' -> Semantics.sat s a ->
     s1vrel (comp_shift s X) (comp_shift (dscons (dsubst s r') s) (chtube X)))
  (STB : forall s, Semantics.sat s a -> cs1 (comp_shift (dscons (dsubst s r) s) (chtube X)) (comp_shift s (chbase X)))
  (HTB : forall s, Semantics.sat (dcomp s dvar) a ->
     cper (ty_subst (scons tube (s1sub tube zeta tau)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta Cr)))
       (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
       (ceval (V tube zeta) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
       (ceval (V (var 0) zeta) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))).

(** The point of the line at the tube's target, at the stage [t]. *)
Local Notation ey t := (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar)) (t in scope function_scope).

Let Qy t : dsubst (dcomp t dvar) r' = dsubst t r'.
Proof. rewrite dsubst_dcomp, dsubst_id; reflexivity. Qed.

Let Qz t : seq (dcomp (ey t) zeta) (dcomp t d).
Proof. intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity. Qed.

Let TA t : cteq A (cenv_shift t R) (dcomp t d) A (cenv_shift t R) (dcomp t d).
Proof.
  apply cteq_shift; [exact GR | exact GR |]; apply cteq_shift; [exact G | exact G |].
  exact (s1v_teq phi Gamma C C HK delta tau tau rho rho Hs G G E).
Qed.

(** Where the cofibration holds, the scrutinee is related in the
    circle to the tube at the target: by [s1coh_tube] off a trivial
    direction, and through the base along one. *)
Lemma cs1_tube_at s : Semantics.sat s a -> cs1 (comp_shift s X) (comp_shift (dscons (dsubst s r') s) (chtube X)).
Proof.
  intros Ha; destruct (Unify.dim_eqb (dsubst s r) (dsubst s r')) eqn:Q.
  - apply Unify.dim_eqb_spec in Q; rewrite <- Q.
    exact (cs1_trans _ _ _ (SD s Q) (cs1_sym _ _ (STB s Ha))).
  - apply ST; [intros Q'; apply Unify.dim_eqb_spec in Q'; congruence | exact Ha].
Qed.

(** The scrutinees of the two instances along the tube related. *)
Lemma cper_self_tube t : Semantics.sat t a ->
  cper TS1 (cenv_shift t env) (ey t) (ceval (s1self zeta tau 0) (cenv_shift t env) (ey t))
    (ceval tube (cenv_shift t env) (ey t)).
Proof.
  intros Ha; assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  apply (cper_self_scrut delta sigma tau rho G); [apply Qz |].
  apply (cper_r_ccof _ _ _ _ (comp_shift (dscons (dsubst (dcomp t dvar) r') t) (chtube X)));
    [exact Et | apply creg_eval, Et
    | exact (ccof_sym _ _ (ccof_tube_cs1envp _ _ _ _ _ t _ (proj1 (creg_tube_base _ RX))
        (proj2 (creg_tube_base _ RX)) Rb Rl GR)) |].
  split; [apply creg_shift, RX | split; [apply creg_shift, (proj1 (creg_tube_base _ RX)) |]]; intros s.
  refine (cs1_comp_eq _ _ _ _ _ _ (cs1_tube_at (dcomp s t) (Semantics.sat_mono _ s _ Ha))).
  - apply comp_eq_sym, comp_eq_shift_comp, RX.
  - eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_shift_comp, (proj1 (creg_tube_base _ RX))].
    apply comp_eq_shift_seq; [exact (proj1 (creg_tube_base _ RX)) |].
    intros [| n]; cbn; [rewrite Qy, dsubst_dcomp |]; reflexivity.
Qed.

Let Esub t (Ha : Semantics.sat t a) :=
  s1self_sub_tube phi Gamma C delta sigma tau rho Hs G HK E X RX t _ (cper_self_tube t Ha).

(** The instance under [s1self] is similar to the [s1ind]. *)
Lemma s1self_sim_l u z e Y Z : seq (dcomp e z) (dcomp u d) ->
  cper Y (cenv_shift u env) e (c0 u) Z -> cper Y (cenv_shift u env) e (ceval (W z) (cenv_shift u env) e) Z.
Proof.
  intros Q P; assert (Eu : cereg (cenv_shift u env)) by apply cereg_shift, E1.
  apply (cper_l_sim _ _ _ (ceval (tm_subst tau (s1var C)) (cenv_shift u R) (dcomp u d)));
    [exact Eu | apply creg_eval, Eu | rewrite s1self_var; apply s1rest_eval_sim, Q |].
  apply (cper_l_eq _ _ _ (c0 u)); [exact Eu | apply creg_eval, cereg_shift, GR | | exact P].
  eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_eval_shift, G | apply comp_eq_eval_shift, GR].
Qed.

(** Along a trivial direction where the cofibration holds, at the
    later stage [u], the [s1ind] is related to the instance along the
    tube at the target: through the instance at the base and the tube
    at the source. *)
Lemma s1self_tube_diag u : Semantics.sat u a -> dsubst u r = dsubst u r' ->
  cper A (cenv_shift u R) (dcomp u d) (c0 u) (ceval (V tube zeta) (cenv_shift u env) (ey u)).
Proof.
  intros Ha Q; assert (Eu : cereg (cenv_shift u env)) by apply cereg_shift, E1.
  assert (Qr : dsubst (dcomp u dvar) r = dsubst (dcomp u dvar) r') by (rewrite !dsubst_dcomp, !dsubst_id; exact Q).
  pose proof (HTB u (proj2 (Semantics.sat_ext _ _ _ (fun n => eq_refl)) Ha)) as P; rewrite Qr in P.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ (s1v_teq _ _ _ _ (HCr zeta) _ _ _ _ _
    (NbeS1indLine.s1line_sat phi delta sigma Hs u _) Eu Eu (Esub u Ha)))) in P.
  apply (proj1 (s1self_teq C delta sigma tau rho G u zeta (ey u) _ _ (Qz u))) in P.
  rewrite <- s1var_base_dshift in P.
  apply (proj1 (cper_r_dsubst _ _ _ _ _ dshift _ _ (dcomp u dvar) (cereg_shift _ _ GR) Eu
    (creg_eval _ _ _ Eu) (fun n => eq_refl))) in P.
  apply (cper_trans _ _ _ _ _ _ _ _ _ (TA u) (s1self_on_base phi Gamma C delta sigma tau rho Hs G HK KK E r r' SD ID u Q)), (cper_sym _ _ _ _ _ _ _ _ (TA u)), P.
Qed.

(** Where the cofibration holds at the later stage [t], the [s1ind] is
    related to its instance along the tube at the target. *)
Theorem s1self_on_tube t : Semantics.sat t a ->
  cper A (cenv_shift t R) (dcomp t d) (c0 t) (ceval (V tube zeta) (cenv_shift t env) (ey t)).
Proof.
  intros Ha; assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  apply (s1self_rel C delta sigma tau rho G t zeta (ey t) _ (Qz t)).
  apply (s1v_rule_sim _ _ _ _ (HCr zeta) (KCr zeta) _ _ _ _ _ (NbeS1indLine.s1line_sat phi delta sigma Hs t _)
    Et Et (Esub t Ha)).
  intros s; pose proof (Semantics.sat_mono _ s _ Ha) as Hs'.
  destruct (Unify.dim_eqb (dsubst (dcomp s t) r) (dsubst (dcomp s t) r')) eqn:Q.
  - right; apply Unify.dim_eqb_spec in Q.
    pose proof (s1self_tube_diag (dcomp s t) Hs' Q) as D.
    apply (proj2 (s1self_teq C delta sigma tau rho G _ zeta _ _ _ (Qz _))), (s1self_sim_l _ zeta _ _ _ (Qz _)) in D.
    assert (Een : ceenv (cenv_shift (dcomp s t) env) (cenv_shift s (cenv_shift t env)))
      by exact (ceenv_sym _ _ (ceenv_shift_comp s t env E1)).
    assert (Qe : seq (ey (dcomp s t)) (dcomp s (ey t)))
      by (intros [| n]; [rewrite !Qy, dsubst_dcomp |]; reflexivity).
    assert (Es : cereg (cenv_shift s (cenv_shift t env))) by apply cereg_shift, Et.
    apply (proj1 (cper_ext_iff _ _ _ _ _ _ _ (cereg_shift _ _ E1) Es Een Qe)) in D.
    refine (cper_r_eq _ _ _ _ _ _ Es (creg_shift _ _ (creg_eval _ _ _ Et)) _
      (cper_l_eq _ _ _ _ _ _ Es (creg_shift _ _ (creg_eval _ _ _ Et)) _ D));
      (eapply comp_eq_trans; [apply comp_eq_eval; [exact Een | exact Qe] | apply comp_eq_sym, comp_eq_eval_shift, Et]).
  - left; exists (comp_shift (dcomp s t) X), (comp_shift (dscons (dsubst (dcomp s t) r') (dcomp s t)) (chtube X)).
    split; [apply IT; [intros Q'; apply Unify.dim_eqb_spec in Q'; congruence | exact Hs'] |].
    split; [apply (c1sim_self delta sigma tau rho G), Qz |].
    replace (dsubst (dcomp s t) r') with (dsubst s (dsubst (dcomp t dvar) r')) by (rewrite Qy, dsubst_dcomp; reflexivity).
    apply (c1sim_cof _ _ _ (c1cof_tube_cs1envp _ _ _ _ _ t _ s (proj1 (creg_tube_base _ RX))
      (proj2 (creg_tube_base _ RX)) Rb Rl GR)), c1sim_refl, creg_shift, creg_eval, Et.
Qed.

End Tube.
