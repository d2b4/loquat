(** The substitution of C4's [s1ind] of a variable (NbeS1indVar.v's
    [s1sub]) at the base of a stuck composition in the circle, related
    in the context of [s1var] (NbeS1indCtx.v's [s1vctx]) under the
    environment of [s1ind_comt] (NbeHcomS1ind.v's [cs1env]), at the
    base's stage [dvar]: the rest by NbeS1indVar.v's [s1var_rest_sub],
    the branch at [base] and the branch at [loop], as a path, by their
    semantic judgments read past the four entries of [cs1env], and the
    variable, the base, by the clauses of [s1per] between the scrutinee,
    a stuck composition, and the other side given by its tube, base and
    cofibration (NbeFillS1.v's [s1parts]), which two stuck compositions
    related by [s1per] give, as does a stuck composition at a later
    stage against its own shifted tube and base. The substitution along
    the tube is related at the stages of the line where the
    composition's cofibration holds, the only ones at which the tube is
    read; there, at the source, it is related to the substitution at the
    base.

    Source: Written here, following C3's NbeS1indSub.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4c) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indCtx,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeCsemSubst, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeSemS1, CartesianUniverses.ContextLaws,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indCtx.
From Loquat.CartesianUniverses Require Import NbeSemPath NbeSemEquiv NbeCsemSubst NbeSbS1 NbeSemS1 ContextLaws.

(** * Past the entries of [cs1env] *)

(** A relation at a type under a substitution, read past four entries
    of an environment and along a substitution of dimensions, is the
    relation at the type itself, at the rest of the environment. *)
Lemma cper_cs1env_rest B tau0 zeta Q E E' c c' : cereg Q -> seq (dcomp E zeta) E' ->
  cper (ty_subst tau0 B) (fun k => Q (4 + k)) E' c c' <->
  cper (ty_subst (s1line_rest zeta tau0) (ty_dsubst zeta B)) Q E c c'.
Proof.
  intros G Qs.
  replace (ty_subst (s1line_rest zeta tau0) (ty_dsubst zeta B))
    with (ty_ren (fun j => 4 + j) (ty_dsubst zeta (ty_subst tau0 B)))
    by (rewrite ty_dsubst_subst, ty_ren_subst; reflexivity).
  rewrite (cper_ty_ren _ _ _ _ _ _ G); symmetry; exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ (fun k => G (4 + k)) Qs).
Qed.

(** * At the base *)

Section Base.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C : ty) (b b' l l' : tm).
Hypotheses (HCv : csv phi (TS1 :: Gamma) C C) (Hb : csem_tm_eq phi Gamma b b' (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l') (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
(** The scrutinee [X], and the other side by its tube [T'], base [B']
    and cofibration [a'], as in NbeS1indLine.v. *)
Variables (X T' B' : comp) (r : dim) (a a' : cof).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (PS : s1parts X r a T' B' a').

(** The stage of the scrutinee, and the base and the branches of
    [cs1env]. *)
Local Notation d := (dcomp sigma delta).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wb' := (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation wl' := (comp_shift sigma (ceval (tm_subst tau' (plam l')) rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).

Let HG : csem_ctx phi Gamma. Proof. exact (proj1 (proj1 (csv_id _ _ _ _ HCv))). Qed.

(** The context of [s1var] at the base's stage. *)
Let HDz : csem_ctx (map (csubst d) phi) (s1vctx (ty_dsubst d C) (dctx d Gamma)).
Proof.
  pose proof (csv_dsubst d _ _ _ _ HCv) as Hz.
  exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ Hz) (csv_dshift _ _ _ _ Hz)).
Qed.

Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb' : creg wb'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl' : creg wl'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; try assumption; apply cereg_shift, G'. Qed.

(** The substitution at the base, related in the context of [s1var]. *)
Theorem s1v_sub_base :
  csub_per (s1vctx (ty_dsubst d C) (dctx d Gamma)) dvar (s1sub (var 0) d tau) env (s1sub (var 0) d tau') env'.
Proof.
  assert (ER : csub_per (dctx d Gamma) dvar (s1line_rest d tau) env (s1line_rest d tau') env')
    by exact (s1var_rest_sub _ _ _ _ _ _ _ _ HG Hs G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl').
  assert (EB : cper (ty_subst (s1line_rest d tau) (s1vbase (ty_dsubst d C))) env dvar
    (ceval (var 2) env dvar) (ceval (var 2) env' dvar)).
  { apply (cper_l_ccof _ _ _ wb); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 2 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ wb'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 2 _ _ E1') |].
    rewrite <- s1vbase_dsubst.
    apply (cper_cs1env_rest _ _ _ _ _ d _ _ E1 (dcomp_id_l d)).
    exact (cper_shift _ _ _ _ _ sigma G (proj2 Hb _ _ _ _ _ Hs G G' E)). }
  split; [split; [split |] |].
  - exact ER.
  - exact EB.
  - cbn [stl s1sub scons].
    apply (cper_l_ccof _ _ _ wl); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 3 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ wl'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 3 _ _ E1') |].
    pose proof (cper_shift _ _ _ _ _ sigma G (proj2 Hp _ _ _ _ _ Hs G G' E)) as P.
    (* A derivation of the path type, from the context's validity. *)
    destruct HDz as ((_ & lp & HP) & _).
    pose proof (HP dvar (stl (stl (s1sub (var 0) d tau))) env (stl (stl (s1sub (var 0) d tau'))) env'
      (s1var_sat phi delta sigma Hs) E1 E1' (conj ER EB)) as Tp.
    assert (Tpp : cteq lp (ty_subst (stl (stl (s1sub (var 0) d tau)))
        (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0))) env dvar
      (ty_subst (stl (stl (s1sub (var 0) d tau))) (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0))) env dvar)
      by exact (cteq_trans lp _ _ _ _ _ _ _ _ _ E1 E1' E1 Tp (cteq_sym lp _ _ _ _ _ _ E1 E1' Tp)).
    destruct Tpp as (Rp & Dp).
    cbn [ty_subst tm_subst] in P, Dp |- *.
    assert (EqL : ty_subst (dlift (stl (stl (s1sub (var 0) d tau)))) (s1vline (ty_dsubst d C)) =
      ty_subst (s1line_rest (dup d) (dlift tau))
        (ty_dsubst (dup d) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))).
    { rewrite <- s1vline_dsubst, s1vline_subst; unfold ty_subst1.
      rewrite !ty_dsubst_subst, !ty_subst_comp; apply ty_subst_ext; intros [| k]; [reflexivity |].
      unfold dlift, stl, s1sub, scons, s1line_rest, tm_dshift; cbn [tm_dsubst tm_subst].
      rewrite tm_dsubst_ren, !tm_dsubst_comp; reflexivity. }
    rewrite EqL in Dp |- *; cbn [stl s1sub scons] in Dp |- *.
    pose proof P as (lq & Rq & Dq & _).
    apply (cper_path_iff _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) Dq) in P.
    destruct P as (Rc & Rc' & P1 & P2 & P3 & P4 & P5).
    assert (Q1 : forall s r0, seq (dcomp (dscons r0 (dcomp s dvar)) (dup d)) (dscons r0 (dcomp s d))).
    { intros s r0 [| n]; [reflexivity |].
      unfold dcomp, dup; cbn [dscons]; rewrite dsubst_comp; destruct (d n); reflexivity. }
    assert (Q0 : forall e, seq (dcomp (dscons e dvar) (dup d)) (dscons e d)).
    { intros e [| n]; [reflexivity |].
      unfold dcomp, dup; cbn [dscons]; destruct (dsubst sigma (delta n)); reflexivity. }
    (* The endpoints, the branch at [base] read past [cs1env]. *)
    assert (Eb : forall e c,
      cper (ty_subst (dlift tau) (ty_subst1 (tloop (dvar 0)) (ty_dshift C))) (cenv_shift sigma rho) (dscons e d)
        c (ceval (tm_subst tau b) (cenv_shift sigma rho) d) ->
      cper (ty_subst (s1line_rest (dup d) (dlift tau))
        (ty_dsubst (dup d) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))) env (dscons e dvar) c (ceval (var 2) env dvar)).
    { intros e c Pe.
      apply (cper_r_ccof _ _ _ _ wb); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 2 _ _ E1) |].
      apply (cper_cs1env_rest _ _ _ _ _ (dscons e d) _ _ E1 (Q0 e)).
      refine (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) Rb _ Pe).
      apply comp_eq_sym, comp_eq_shift_eval, G. }
    apply (proj2 (cper_path_iff _ _ _ _ _ _ _ _ _ E1 Dp)).
    split; [exact Rc | split; [exact Rc' |]].
    split; [intros s r0; apply (cper_cs1env_rest _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (Q1 s r0)), P1 |].
    split; [apply Eb, P2 | split; [apply Eb, P3 | split; [apply Eb, P4 | apply Eb, P5]]].
  - cbn [s1sub scons ty_subst].
    pose proof (proj2 (creg_tube_base _ RX)) as RB.
    apply (cper_l_ccof _ _ _ (chbase X)); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 0 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ B'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 0 _ _ E1') |].
    apply (proj2 (cper_s1_iff _ _ _ _ E1)); split; [exact RB | split; [exact RB' |]].
    exact (proj1 (proj2 (proj2 PS))).
Qed.

(** The substitution along the tube, at the stages of the line where
    the composition's cofibration holds: the rest and the branches are
    those at the base, shifted and read one dimension later, and the
    variable, the tube at the line's dimension, is related by
    NbeFillS1.v's [fill_s1_tube]. *)
Theorem s1v_sub_tube s y : Semantics.sat (dcomp s dvar) a ->
  csub_per (s1vctx (ty_dsubst (dcomp dshift d) C) (dctx (dcomp dshift d) Gamma)) (dscons y (dcomp s dvar))
    (s1sub (papp (var 1) (dvar 0)) (dcomp dshift d) tau) (cenv_shift s env)
    (s1sub (papp (var 1) (dvar 0)) (dcomp dshift d) tau') (cenv_shift s env').
Proof.
  intros Ha.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  assert (Es' : cereg (cenv_shift s env')) by apply cereg_shift, E1'.
  assert (B : csub_per (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0) :: s1vbase (ty_dsubst d C) :: dctx d Gamma)
    (dcomp s dvar) (stl (s1sub (var 0) d tau)) (cenv_shift s env) (stl (s1sub (var 0) d tau')) (cenv_shift s env'))
    by exact (proj1 (csem_shift _ _ _ _ _ _ _ s HDz (s1var_sat phi delta sigma Hs) E1 E1' s1v_sub_base)).
  split.
  - apply (csub_per_dsubst _ _ (dscons y (dcomp s dvar)) dshift _ _ _ _ Es Es') in B; [| intros n; reflexivity].
    assert (Ectx : dctx dshift (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0) :: s1vbase (ty_dsubst d C) :: dctx d Gamma)
      = TPath (s1vline (ty_dsubst (dcomp dshift d) C)) (var 0) (var 0) :: s1vbase (ty_dsubst (dcomp dshift d) C)
        :: dctx (dcomp dshift d) Gamma).
    { cbn [dctx map ty_dsubst tm_dsubst]; fold (dctx dshift (dctx d Gamma)).
      rewrite s1vline_dsubst, s1vbase_dsubst, ty_dsubst_comp, dctx_comp; reflexivity. }
    rewrite Ectx in B.
    refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B); intros [| [| k]]; try reflexivity;
      cbn [stl s1sub scons]; unfold s1line_rest; rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity.
  - exact (fill_s1_tube _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') RX RT' RB' Rb Rb' Rl Rl' PS s y Ha).
Qed.

(** The substitution along the tube at the source of the composition,
    related to the substitution at the base, at the stages where the
    composition's cofibration holds: the rest and the branches are
    those along the tube, related to themselves in the context, and
    the variable, the tube at the source, is related to the base by
    NbeFillS1.v's [fill_s1_tube_base]. *)
Theorem s1v_sub_src s : Semantics.sat (dcomp s dvar) a ->
  csctx (s1vctx (ty_dsubst (dcomp dshift d) C) (dctx (dcomp dshift d) Gamma))
    (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)) ->
  csub_per (s1vctx (ty_dsubst (dcomp dshift d) C) (dctx (dcomp dshift d) Gamma))
    (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (s1sub (papp (var 1) (dvar 0)) (dcomp dshift d) tau) (cenv_shift s env)
    (s1sub (var 0) (dcomp dshift d) tau) (cenv_shift s env).
Proof.
  intros Ha HD.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  split.
  - destruct HD as (HD & _).
    exact (csub_per_refl_l _ _ _ _ _ _ HD Es (cereg_shift _ _ E1') (proj1 (s1v_sub_tube s _ Ha))).
  - pose proof (fill_s1_tube_base _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) RX Rb Rl PS s Ha) as P.
    apply (cper_r_ccof _ _ _ _ (comp_shift s (ceval (var 0) env dvar))); [exact Es | apply creg_eval, Es | | exact P].
    eapply ccof_trans; [apply ccof_shift, ccof_var, E1 | apply ccof_sym, (ccof_var 0 _ _ Es)].
Qed.

End Base.
