(** The substitution of C3's [s1ind] of a variable (NbeS1indVar.v's
    [s1sub]) at the base of a stuck composition in the circle, related
    in the context of [s1var] (NbeS1indCtx.v's [s1vctx]) under the
    environment of [s1ind_comt] (NbeHcomS1ind.v's [cs1env]), at the
    base's stage [dvar]: the rest by NbeS1indVar.v's [s1var_rest_sub],
    the branch at [base] and the branch at [loop], as a path, by
    their semantic judgments read past the four entries of [cs1env],
    and the variable, the base, by the clauses of [cs1] between the
    scrutinee, a stuck composition, and the other side given by its
    tube, base and cofibration (NbeFillS1.v's [s1parts]), which two
    stuck compositions related by [cs1] give, as does a stuck
    composition at a later stage against its own shifted tube and
    base. The substitution along the tube is related at
    the stages of the line where the composition's cofibration holds,
    the only ones at which the tube is read; there, at the source, it
    is related to the substitution at the base.

    Source: Written here, for the premises of C3's NbeSemS1indStage.v,
    NbeSemS1indLoop.v and NbeSemS1indNe.v at the instances of
    NbeS1indVar.v, after Sterling and Angiuli, arXiv 2101.11479v2,
    Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indCtx, CartesianCircle.NbeFillS1,
    CartesianCircle.NbePerShift, CartesianCircle.NbePerShiftGlue,
    CartesianCircle.NbeValidSubst,
    CartesianCircle.NbeSemPath, CartesianCircle.SubstLaws,
    CartesianCircle.ContextLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeS1indCtx.
From Loquat.CartesianCircle Require Import NbeFillS1 NbePerShift NbePerShiftGlue NbeSemPath
  NbeValidSubst SubstLaws ContextLaws.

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
Hypotheses (Hb : csem_tm_eq phi Gamma b b' (s1vbase C))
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
  split; [split; [split |] |].
  - exact (s1var_rest_sub _ _ _ _ _ _ _ G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl').
  - cbn [stl s1sub scons].
    apply (cper_l_ccof _ _ _ wb); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 2 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ wb'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 2 _ _ E1') |].
    rewrite <- s1vbase_dsubst.
    apply (cper_cs1env_rest _ _ _ _ _ d _ _ E1 (dcomp_id_l d)).
    exact (cper_shift _ _ _ _ _ sigma G (proj2 Hb _ _ _ _ _ Hs G G' E)).
  - cbn [stl s1sub scons].
    apply (cper_l_ccof _ _ _ wl); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 3 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ wl'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 3 _ _ E1') |].
    pose proof (cper_shift _ _ _ _ _ sigma G (proj2 Hp _ _ _ _ _ Hs G G' E)) as P.
    cbn [ty_subst tm_subst] in P |- *.
    assert (EqL : ty_subst (dlift (stl (stl (s1sub (var 0) d tau)))) (s1vline (ty_dsubst d C)) =
      ty_subst (s1line_rest (dup d) (dlift tau))
        (ty_dsubst (dup d) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))).
    { rewrite <- s1vline_dsubst, s1vline_subst; unfold ty_subst1.
      rewrite !ty_dsubst_subst, !ty_subst_comp; apply ty_subst_ext; intros [| k]; [reflexivity |].
      unfold dlift, stl, s1sub, scons, s1line_rest, tm_dshift; cbn [tm_dsubst tm_subst].
      rewrite tm_dsubst_ren, !tm_dsubst_comp; reflexivity. }
    rewrite EqL; cbn [stl s1sub scons].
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
      apply comp_eq_sym, comp_eq_eval_shift, G. }
    split; [exact Rc | split; [exact Rc' |]].
    split; [intros s r0; apply (cper_cs1env_rest _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (Q1 s r0)), P1 |].
    split; [apply Eb, P2 | split; [apply Eb, P3 | split; [apply Eb, P4 | apply Eb, P5]]].
  - cbn [s1sub scons ty_subst].
    pose proof (proj2 (creg_tube_base _ RX)) as RB.
    apply (cper_l_ccof _ _ _ (chbase X)); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 0 _ _ E1) |].
    apply (cper_r_ccof _ _ _ _ B'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 0 _ _ E1') |].
    split; [exact RB | split; [exact RB' |]].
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
    by exact (proj1 (csub_per_shift _ _ _ _ _ _ s E1 E1' s1v_sub_base)).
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
