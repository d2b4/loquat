(** The substitution [s1self] of C4's NbeS1indSelf.v, under which
    [s1var] is the [s1ind] of a variable read in the larger context of
    [s1ind_comt]'s environment, related to NbeS1indVar.v's [s1sub] in
    the context of [s1var], under that environment shifted to a later
    stage: at the base ([s1self_sub_base], [s1self_sub_at]) and along
    the tube ([s1self_sub_tube]), given the scrutinees related. The rest
    is NbeS1indVar.v's [s1var_rest_sub]; the branch at [base] is the
    substitution's own entry, read past the four entries of the
    environment by NbeS1indSub.v's [cper_cs1env_rest]; the branch at
    [loop] is the entry related to its eta-expansion, the environment's
    entry, by NbeSemPathLam.v's [csem_path_eta] at the variable.

    Source: Written here, following C3's NbeS1indSelfSub.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4d) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indSelf,
    CartesianUniverses.NbeS1indSub, CartesianUniverses.NbeSemPathLam,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeValidSubst,
    CartesianUniverses.NbeSbS1, CartesianUniverses.ContextLaws,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indSelf NbeS1indSub.
From Loquat.CartesianUniverses Require Import NbeSemPathLam NbeSemEquiv NbeValidSubst NbeSbS1 ContextLaws.

(** The type of the branch at [loop] in the context of [s1var], under
    the substitution's rest at [ζ], is its type in the variable's own
    context read at [ζ]. *)
Lemma s1self_path_ty d tau C :
  ty_subst (s1line_rest d tau) (ty_dsubst d (ty_ren S (ty_ren S (TPath (s1vline C) (var 0) (var 0))))) =
  ty_subst (scons (s1line_rest d tau 2) (s1line_rest d tau))
    (TPath (s1vline (ty_dsubst d (ty_ren (up_ren (fun k => 3 + k)) C))) (var 0) (var 0)).
Proof.
  cbn [ty_ren ty_dsubst ty_subst tm_ren tm_dsubst tm_subst]; f_equal.
  rewrite !s1vline_subst, !ty_ren_subst, ty_dsubst_subst, ty_subst_comp, ty_dsubst_up_shift.
  rewrite ty_dsubst_ren, <- ty_ren_dshift, ty_subst_ren, ty_subst_comp.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

Section Self.

(** One side of NbeS1indSub.v's [Base], with the branches the
    variable's own, [var 2] and the eta-expansion of [var 1]. *)
Variables (phi : list cof) (Gamma : list ty) (C : ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (HK : csv phi (TS1 :: Gamma) C C)
  (E : csub_per (s1vctx C Gamma) delta tau rho tau rho).
Variables (X : comp).
Hypotheses (RX : creg X).

Local Notation Cr := (ty_ren (up_ren (fun k => 3 + k)) C).
Local Notation Gs := (s1vctx C Gamma).
Local Notation d := (dcomp sigma delta).
Local Notation R := (cenv_shift sigma rho).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau (var 2)) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam (papp (var 1) (dvar 0)))) rho delta)).
Local Notation env := (cs1env X wb wl R).

(** The context of [s1var], and the context at the base's stage. *)
Let HG : csem_ctx phi Gs.
Proof. exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK)). Qed.

Let HDz : csem_ctx (map (csubst d) phi) (s1vctx (ty_dsubst d Cr) (dctx d Gs)).
Proof.
  pose proof (csv_dsubst d _ _ _ _ (s1v_csv _ _ _ _ HK)) as Hz.
  exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ Hz) (csv_dshift _ _ _ _ Hz)).
Qed.

Let HDt : csem_ctx (map (csubst d) phi)
  (TPath (s1vline (ty_dsubst d Cr)) (var 0) (var 0) :: s1vbase (ty_dsubst d Cr) :: dctx d Gs).
Proof. exact (proj1 HDz). Qed.

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; assumption. Qed.

(** As NbeS1indSelf.v's [s1rest_eval_sim], at the base's stage. *)
Lemma s1self_rest_sim u : csim (ceval (tm_ren (fun j => 4 + j) (tm_dsubst d u)) env dvar) (ceval u R d).
Proof.
  apply csim_eval; intros m; exists (fun j => 4 + j), d.
  split; [reflexivity | split; [intros n; unfold dcomp; apply dsubst_id | intros k; apply vsim_refl]].
Qed.

(** The rest and the branches, at the base. *)
Lemma s1self_tail_base :
  csub_per (TPath (s1vline (ty_dsubst d Cr)) (var 0) (var 0) :: s1vbase (ty_dsubst d Cr) :: dctx d Gs) dvar
    (stl (s1self d tau)) env (stl (s1sub (var 0) d tau)) env.
Proof.
  split; [split |].
  - exact (s1var_rest_sub _ _ _ _ _ _ _ _ HG Hs G G E _ _ _ _ _ _ _ RX (proj1 (creg_tube_base _ RX))
      (proj2 (creg_tube_base _ RX)) Rb Rb Rl Rl).
  - cbn [stl s1sub s1self scons].
    apply (cper_r_ccof _ _ _ _ wb); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 2 _ _ E1) |].
    replace (ty_subst (stl (stl (stl (s1self d tau)))) (s1vbase (ty_dsubst d Cr)))
      with (ty_subst (s1line_rest d tau) (ty_dsubst d (ty_ren (fun k => 3 + k) (s1vbase C))))
      by (rewrite <- s1vbase_dsubst; unfold s1vbase; rewrite ty_ren_subst1; reflexivity).
    apply (cper_cs1env_rest _ _ _ _ _ d _ _ E1 (dcomp_id_l d)); rewrite ty_subst_ren.
    pose proof (cper_shift _ _ _ _ _ sigma G (proj2 (proj1 (proj1 E)))) as P.
    apply (cper_l_sim _ _ _ (ceval (tau 2) R d)); [exact GR | apply creg_eval, E1 | apply s1self_rest_sim |].
    apply (cper_l_eq _ _ _ wb); [exact GR | apply creg_eval, GR | apply comp_eq_shift_eval, G | exact P].
  - cbn [stl s1sub s1self scons].
    apply (cper_r_ccof _ _ _ _ wl); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 3 _ _ E1) |].
    pose proof (csem_path_eta _ _ _ _ _ _ (csem_var _ _ 1 (ty_ren S (ty_ren S (TPath (s1vline C) (var 0) (var 0))))
      HG (in_there _ _ _ _ (in_here _ _)))) as Eta.
    match goal with |- cper ?T _ _ _ _ =>
      replace T with (ty_subst (s1line_rest d tau) (ty_dsubst d (ty_ren S (ty_ren S
        (TPath (s1vline C) (var 0) (var 0)))))) by (rewrite s1self_path_ty; reflexivity) end.
    apply (cper_cs1env_rest _ _ _ _ _ d _ _ E1 (dcomp_id_l d)).
    pose proof (cper_shift _ _ _ _ _ sigma G (proj2 Eta _ _ _ _ _ Hs G G E)) as P.
    apply (cper_l_sim _ _ _ (ceval (tau 1) R d)); [exact GR | apply creg_eval, E1 | apply s1self_rest_sim |].
    apply (cper_l_eq _ _ _ (comp_shift sigma (ceval (tm_subst tau (var 1)) rho delta)));
      [exact GR | apply creg_eval, GR | apply comp_eq_shift_eval, G | exact P].
Qed.

(** At the base, given the scrutinees related. *)
Theorem s1self_sub_base :
  cper TS1 env dvar (ceval (s1line_rest d tau 0) env dvar) (ceval (var 0) env dvar) ->
  csub_per (s1vctx (ty_dsubst d Cr) (dctx d Gs)) dvar (s1self d tau) env (s1sub (var 0) d tau) env.
Proof. intros P0; exact (conj s1self_tail_base P0). Qed.

(** At a later stage [t], given the scrutinees related there. *)
Theorem s1self_sub_at t :
  cper TS1 (cenv_shift t env) (dcomp t dvar) (ceval (s1line_rest d tau 0) (cenv_shift t env) (dcomp t dvar))
    (ceval (var 0) (cenv_shift t env) (dcomp t dvar)) ->
  csub_per (s1vctx (ty_dsubst d Cr) (dctx d Gs)) (dcomp t dvar) (s1self d tau) (cenv_shift t env)
    (s1sub (var 0) d tau) (cenv_shift t env).
Proof.
  intros P0; exact (conj (csem_shift _ _ _ _ _ _ _ t HDt (s1var_sat phi delta sigma Hs) E1 E1 s1self_tail_base) P0).
Qed.

(** Along the tube, at the stage [t] and the direction [y], given the
    scrutinee related to the tube there. *)
Theorem s1self_sub_tube t y :
  cper TS1 (cenv_shift t env) (dscons y (dcomp t dvar))
    (ceval (s1line_rest (dcomp dshift d) tau 0) (cenv_shift t env) (dscons y (dcomp t dvar)))
    (ceval (papp (var 1) (dvar 0)) (cenv_shift t env) (dscons y (dcomp t dvar))) ->
  csub_per (s1vctx (ty_dsubst (dcomp dshift d) Cr) (dctx (dcomp dshift d) Gs)) (dscons y (dcomp t dvar))
    (s1self (dcomp dshift d) tau) (cenv_shift t env) (s1sub (papp (var 1) (dvar 0)) (dcomp dshift d) tau)
    (cenv_shift t env).
Proof.
  intros P0; split; [| exact P0].
  assert (Es : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  pose proof (csem_shift _ _ _ _ _ _ _ t HDt (s1var_sat phi delta sigma Hs) E1 E1 s1self_tail_base) as B.
  apply (csub_per_dsubst _ _ (dscons y (dcomp t dvar)) dshift _ _ _ _ Es Es) in B; [| intros n; reflexivity].
  assert (Ectx : dctx dshift (TPath (s1vline (ty_dsubst d Cr)) (var 0) (var 0) :: s1vbase (ty_dsubst d Cr) :: dctx d Gs)
    = TPath (s1vline (ty_dsubst (dcomp dshift d) Cr)) (var 0) (var 0) :: s1vbase (ty_dsubst (dcomp dshift d) Cr)
      :: dctx (dcomp dshift d) Gs).
  { cbn [map ty_dsubst tm_dsubst]; fold (dctx dshift (dctx d Gs)).
    rewrite s1vline_dsubst, s1vbase_dsubst, ty_dsubst_comp, dctx_comp; reflexivity. }
  rewrite Ectx in B.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B); intros [| [| k]];
    cbn [stl s1sub s1self scons]; try reflexivity;
    unfold s1line_rest; rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity.
Qed.

End Self.
