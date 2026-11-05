(** The third premise of C4's NbeS1indStuck.v's [s1v_com_stuck], at a
    later stage [s] where a stuck scrutinee [X] reads a stuck
    composition [Xs] again: under the environment of [s1ind_comt] at
    [Xs], the instance of [s1var] along the tube at the source related
    to that at the base, where the cofibration holds. No pair of [s1coh]
    (NbePerS1.v) relates the tube of [Xs] at the source to its base, and
    NbeS1indRule.v's [s1vrel] has no symmetry or transitivity to compose
    them from the pairs that do, so the relation is composed in the
    model instead, at the line's end: the instances under [Xs] are
    related to those under the shifted tube, base and branches of [X]
    (NbeS1indStuckInst.v, through NbeS1indCom.v's [s1v_com_tube] and
    [s1v_com_base]), and there the instance along the tube at the source
    is related to that at the base by NbeS1indInst.v's [s1v_inst_src] at
    [X], from [s1vrel] at [X]'s own tube at the source against its base,
    shifted to [s] ([s1v_stuck_src_shift], with NbeS1indVar.v's
    [s1var_dsubst_seq]).

    Source: Written here, following C3's NbeS1indStuckSrc.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4d) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indStuckInst,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeSemS1,
    CartesianInterval.Instances, CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianUniverses Require Export NbeS1indStuckInst.
From Loquat.CartesianUniverses Require Import NbeNeApp NbeSbS1 NbeSemEquiv NbeSemS1.

Section StuckSrc.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta tau rho tau rho).
Variables (C : ty) (b l u : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C) (KC : ckanv phi (TS1 :: Gamma) C C)
  (Hb : csem_tm_eq phi Gamma b b (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
Variables (r r' : dim) (a : cof).

(** As in NbeS1indStuckInst.v. *)
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).

Hypotheses (PX : cper TS1 (cenv_shift sigma rho) (dcomp sigma delta) X X) (H : chcom X r r' a).

Variables (s : stage) (a1 : cof).
Hypotheses (Q : dsubst s r <> dsubst s r') (Ha : ~ Semantics.sat s a).

Local Notation ds := (dcomp (dcomp s sigma) delta).
Local Notation zs := (dcomp dshift (dcomp (dcomp s sigma) delta)).
Local Notation Xs := (comp_shift (dcomp s sigma) (ceval u rho delta)).
Local Notation wbs := (comp_shift (dcomp s sigma) (ceval (tm_subst tau b) rho delta)).
Local Notation wls := (comp_shift (dcomp s sigma) (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation envs := (cs1env Xs wbs wls (cenv_shift (dcomp s sigma) rho)).
Local Notation envs' := (cs1envp (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) (comp_shift s wb)
  (comp_shift s wl) (cenv_shift (dcomp s sigma) rho)).
Local Notation envi := (cs1envp (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) wbs wls
  (cenv_shift (dcomp s sigma) rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation T x z C0 :=
  (ty_subst (scons x (s1sub x z tau)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z C0 := (tm_subst (s1sub x z tau) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).

Hypotheses (H1 : chcom Xs (dsubst s r) (dsubst s r') a1)
  (Ha1 : forall s', Semantics.sat s' a1 <-> Semantics.sat s' (csubst s a)).

(** [s1vrel] at the bases and the tubes, as in NbeS1indStuckInst.v,
    and at the tube of [X] at the source against its base, where [X]'s
    cofibration holds. *)
Hypotheses (IB : forall s', s1vrel (comp_shift s' (chbase Xs)) (comp_shift s' (comp_shift s (chbase X))))
  (IT : forall s' x, Semantics.sat s' a1 ->
     s1vrel (comp_shift (dscons x s') (chtube Xs)) (comp_shift (dscons x s') (comp_shift (dup s) (chtube X))))
  (ITX : forall s', Semantics.sat s' a ->
     s1vrel (comp_shift (dscons (dsubst s' r) s') (chtube X)) (comp_shift s' (chbase X))).

Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RXs : creg Xs. Proof. apply creg_shift, creg_eval, G. Qed.
Let RT' : creg (comp_shift (dup s) (chtube X)). Proof. apply creg_shift, (proj1 (creg_tube_base _ RX)). Qed.
Let RB' : creg (comp_shift s (chbase X)). Proof. apply creg_shift, (proj2 (creg_tube_base _ RX)). Qed.

Let PS := s1v_parts_stuck delta sigma rho G u r r' a PX H s a1 Q Ha H1 Ha1.

(** The branches at [s ∘ σ] are those at [σ] shifted to [s]. *)
Let Es : cereg envs.
Proof. apply cereg_cs1env; first [exact RXs | apply creg_shift, creg_eval, G | apply cereg_shift, G]. Qed.
Let Es' : cereg envs'.
Proof.
  apply cereg_cs1envp; first [exact RT' | exact RB' | apply creg_shift, creg_shift, creg_eval, G | apply cereg_shift, G].
Qed.

Let Ee : ceenv envi envs'.
Proof. apply ceenv_cs1envp_branches; apply comp_eq_sym, comp_eq_shift_comp, creg_eval, G. Qed.

(** * The tube at the source against the base *)

Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation ey t := (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar)) (t in scope function_scope).

Let HG : csem_ctx phi Gamma. Proof. exact (proj1 (proj1 (csv_id _ _ _ _ HC))). Qed.

Let S0 : s1per X X.
Proof.
  destruct (proj1 (cper_s1_iff _ _ _ _ (cereg_shift _ _ G)) PX) as (_ & _ & P).
  exact (s1per_ext _ _ (P dvar) _ _ (comp_eq_shift_dvar _ RX) (comp_eq_shift_dvar _ RX)).
Qed.

Let E1 : cereg env.
Proof. apply cereg_cs1env; first [exact RX | apply creg_shift, creg_eval, G | apply cereg_shift, G]. Qed.

(** Under the shifted tube, base and branches of [X], the instance
    along the tube at the source is related to that at the base: by
    [s1v_inst_src] at [σ], with [X]'s own tube and base, shifted to
    [s]. *)
Lemma s1v_stuck_src_shift t : Semantics.sat (dcomp t dvar) a1 ->
  cper (T tube zs C) (cenv_shift t envs') (ey t) (ceval (V tube zs C) (cenv_shift t envs') (ey t))
    (ceval (V (var 0) zs C) (cenv_shift t envs') (ey t)).
Proof.
  intros Hx.
  assert (Ha' : Semantics.sat (dcomp (dcomp t s) dvar) a).
  { refine (proj1 (Semantics.sat_ext _ _ _ _) (proj1 (Semantics.sat_csubst _ _ _) (proj1 (Ha1 _) Hx))).
    intros n; unfold dcomp; cbn; destruct (s n); reflexivity. }
  pose proof (s1v_inst_src phi Gamma delta sigma tau tau rho rho Hs G G E C C b b l l HC KC Hb Hp X _ _ r a a RX
    (proj1 (creg_tube_base _ RX)) (proj2 (creg_tube_base _ RX)) (s1parts_s1per _ _ _ _ _ _ S0 H H) ITX
    (dcomp t s) Ha') as K0.
  assert (Qz : seq (dcomp (dup s) zeta) zs).
  { intros n; unfold dcomp; cbn; induction (delta n); cbn; try reflexivity; destruct (sigma _); reflexivity. }
  assert (Q0 : seq (dcomp (ey t) (dup s)) (dscons (dsubst (dcomp (dcomp t s) dvar) r) (dcomp (dcomp t s) dvar))).
  { intros [| m]; cbn.
    - rewrite <- dsubst_dcomp; apply dsubst_seq; intros k; unfold dcomp; cbn; destruct (s k); reflexivity.
    - unfold dcomp; cbn; destruct (s m); reflexivity. }
  assert (Gt : cereg (cenv_shift t envs')) by apply cereg_shift, Es'.
  assert (Hen : ceenv (cenv_shift (dcomp t s) env) (cenv_shift t envs')).
  { eapply ceenv_trans; [apply ceenv_sym, ceenv_shift_comp, E1 |]; apply ceenv_shift.
    eapply ceenv_trans; [apply ceenv_shift_cs1envp, (proj1 (creg_tube_base _ RX)) |].
    unfold cs1envp; repeat apply ceenv_ccons; try apply comp_eq_refl; apply ceenv_shift_comp, G. }
  assert (EV : forall x, tm_dsubst (dup s) x = x -> V x zs C = tm_dsubst (dup s) (V x zeta C))
    by (intros x Ex; rewrite (s1var_dsubst_seq _ _ _ _ _ _ Qz), Ex; reflexivity).
  assert (ET : forall x, tm_dsubst (dup s) x = x -> T x zs C = ty_dsubst (dup s) (T x zeta C))
    by (intros x Ex; rewrite (s1var_ty_dsubst_seq _ _ _ _ _ _ Qz), Ex; reflexivity).
  rewrite (ET tube eq_refl), (EV tube eq_refl), (EV (var 0) eq_refl).
  apply (proj2 (cper_ty_dsubst_seq _ (dup s) _ (ey t) _ _ _ Gt Q0)).
  apply (proj2 (cper_l_dsubst _ _ _ _ _ (dup s) _ (ey t) _ Gt Gt (creg_eval _ _ _ Gt) Q0)).
  apply (proj2 (cper_r_dsubst _ _ _ _ _ (dup s) _ (ey t) _ Gt Gt (creg_eval _ _ _ Gt) Q0)).
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ E1) Gt Hen (seq_refl _)).
  refine (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ E1) (creg_eval _ _ _ Gt) (comp_eq_eval _ _ _ _ _ Hen (seq_refl _))
    (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ E1) (creg_eval _ _ _ Gt) (comp_eq_eval _ _ _ _ _ Hen (seq_refl _)) K0)).
Qed.

(** The tube at the source against the base, under the environment at
    [Xs], where the cofibration holds: through the other side, at the
    line's end, as NbeS1indCom.v's [s1v_com_tube] and [s1v_com_base]
    relate the instances under [Xs] to those under the shifted parts,
    which [s1v_stuck_src_shift] relates. *)
Theorem s1v_stuck_src t : Semantics.sat (dcomp t dvar) a1 ->
  cper (T tube zs C) (cenv_shift t envs) (ey t)
    (ceval (V tube zs C) (cenv_shift t envs) (ey t)) (ceval (V (var 0) zs C) (cenv_shift t envs) (ey t)).
Proof.
  intros Hx.
  assert (Rbs : creg wbs) by apply creg_shift, creg_eval, G.
  assert (Rls : creg wls) by apply creg_shift, creg_eval, G.
  assert (Rbs' : creg (comp_shift s wb)) by apply creg_shift, creg_shift, creg_eval, G.
  assert (Rls' : creg (comp_shift s wl)) by apply creg_shift, creg_shift, creg_eval, G.
  assert (Gt : cereg (cenv_shift t envs)) by apply cereg_shift, Es.
  assert (Gt' : cereg (cenv_shift t envs')) by apply cereg_shift, Es'.
  destruct (s1v_com_teq_tube phi Gamma delta (dcomp s sigma) tau tau rho rho HG Hs G G E C C HC Xs _ _ wbs
    (comp_shift s wb) wls (comp_shift s wl) RXs RT' RB' Rbs Rbs' Rls Rls' (dsubst s r) a1 (csubst s a) PS t
    (dsubst (dcomp t dvar) (dsubst s r)) Hx) as (lq & TQ).
  apply (proj1 (cper_teq lq _ _ _ _ _ _ _ _ Gt Gt TQ)).
  apply (cper_trans _ _ _ _ _ _ Gt (s1v_com_tube phi Gamma delta (dcomp s sigma) tau tau rho rho HG Hs G G E C C
    HC Xs _ _ wbs (comp_shift s wb) wls (comp_shift s wl) RXs RT' RB' Rbs Rbs' Rls Rls' (dsubst s r) a1 (csubst s a)
    PS (s1v_stuck_tube phi Gamma delta sigma tau rho Hs G E C b l u HC KC Hb Hp r r' a PX H s a1 Q Ha H1 Ha1 IT) t _ Hx)).
  apply (cper_trans _ _ _ _ (ceval (V (var 0) zs C) (cenv_shift t envs') (ey t)) _ Gt).
  - (* through the shifted parts *)
    pose proof (s1v_sub_tube phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C b b l l HC Hb Hp Xs _ _
      (dsubst s r) a1 (csubst s a) RXs RT' RB' PS t (dsubst (dcomp t dvar) (dsubst s r)) Hx) as Esub.
    destruct (s1v_lvl _ _ _ _ (csv_dsubst zs _ _ _ _ HC)) as (lC & HCm & _).
    pose proof (s1v_teq _ _ _ _ lC HCm _ _ _ _ _
      (s1line_sat phi delta (dcomp s sigma) Hs t (dsubst (dcomp t dvar) (dsubst s r))) Gt
      (cereg_shift _ _ (cereg_cs1envp _ _ _ _ _ RT' RB' Rbs Rls (cereg_shift _ _ G))) Esub) as TE.
    apply (cteq_eenv lC _ _ _ _ _ _ _ _ _ _ Gt (cereg_shift _ _ (cereg_cs1envp _ _ _ _ _ RT' RB' Rbs Rls
      (cereg_shift _ _ G))) Gt Gt' (ceenv_refl _) (seq_refl _) (ceenv_shift _ _ _ Ee) (seq_refl _)) in TE.
    apply (proj2 (cper_teq lq _ _ _ _ _ _ _ _ Gt Gt TQ)).
    apply (proj2 (cper_teq lC _ _ _ _ _ _ _ _ Gt Gt' TE)).
    exact (s1v_stuck_src_shift t Hx).
  - (* at the base *)
    apply (cper_sym _ _ _ _ _ Gt).
    pose proof (cper_shift _ _ _ _ _ t Es (s1v_com_base phi Gamma delta (dcomp s sigma) tau tau rho rho HG Hs G G E C C
      HC Xs _ _ wbs (comp_shift s wb) wls (comp_shift s wl) RXs RT' RB' Rbs Rbs' Rls Rls' (dsubst s r) a1
      (csubst s a) PS (s1v_stuck_base phi Gamma delta sigma tau rho Hs G E C b l u HC KC Hb Hp r r' a PX H s a1 Q Ha H1 Ha1 IB))) as B.
    assert (Qe : seq (dcomp t (dscons (dsubst dvar (dsubst s r)) dvar)) (ey t))
      by (intros [| n]; cbn; [rewrite dsubst_dcomp |]; reflexivity).
    apply (cper_eenv _ _ _ _ _ _ _ Gt Gt (ceenv_refl _) Qe) in B.
    rewrite <- s1var_base_dshift.
    apply (proj2 (cper_l_dsubst _ _ _ _ _ dshift _ (ey t) (dcomp t dvar) Gt Gt (creg_eval _ _ _ Gt') (fun n => eq_refl))).
    apply (proj2 (cper_r_dsubst _ _ _ _ _ dshift _ (ey t) (dcomp t dvar) Gt Gt' (creg_eval _ _ _ Gt) (fun n => eq_refl))).
    refine (cper_r_eq _ _ _ _ _ _ Gt (creg_eval _ _ _ Gt') (comp_eq_shift_eval _ _ _ _ Es')
      (cper_l_eq _ _ _ _ _ _ Gt (creg_eval _ _ _ Gt) (comp_eq_shift_eval _ _ _ _ Es) B)).
Qed.

End StuckSrc.
