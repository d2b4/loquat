(** The two [s1ind]s inside C4's [s1ind_comt] (NbeHcomS1ind.v), at
    the scrutinee's base and along its tube, as instances of the
    [s1ind] of a variable, [s1var]: under a substitution ([s1sub])
    that sends the variable to the base, [var 0], or to the tube at
    the line's dimension, [papp (var 1) (dvar 0)], the branches at
    [loop] and at [base] to their entries of [cs1env] (NbeHcomS1ind.v),
    and the rest of the context to the motive's substitution at the
    stage, past those entries ([s1line_rest], NbeS1indLine.v). The
    rests of two such substitutions, the other side's given by its tube
    and base, are related at the base's stage, as NbeS1indLine.v
    relates them along the tube's line. So the rule
    of [s1ind] at [base], at [loop] and at neutrals applies to the
    base and to the tube of a stuck composition with the scrutinee
    taken as a variable. The types of the instances are the motive
    under those substitutions, the one at the base read at the base's
    stage from the line's dimensions ([s1var_ty], [s1var_ty_base]);
    under a substitution of dimensions, an instance and its type are
    those at the substituted dimensions ([s1var_dsubst_seq],
    [s1var_ty_dsubst_seq]).

    The variable's instances are the terms of [s1ind_comt] themselves,
    not terms similar to them: the tube's scrutinee is read through
    [papp], two fuels after a variable bound to the tube would be, and
    the branch at [loop] is the eta-expansion [papp (var 3) (dvar 0)],
    which is not similar to the branch it expands.

    Source: Written here, following C3's NbeS1indVar.v (CartesianCircle),
    unchanged but for C4's shift of related substitutions, which asks
    the context valid (NbeSemDsubst.v's [csem_shift]; part (n3d8d4b4b)
    of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indLine, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSemJudg, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeRegular, CartesianUniverses.SubstLaws,
    CartesianUniverses.ContextLaws, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeS1indLine.
From Loquat.CartesianUniverses Require Import NbeSemDsubst NbeSemJudg NbeSbS1 NbeRegular SubstLaws ContextLaws.

(** * The [s1ind] of a variable *)

(** The [s1ind] of the variable [0], with the branch at [loop] the
    variable [1] read at the bound dimension and the branch at [base]
    the variable [2]. *)
Definition s1var (C : ty) : tm :=
  s1ind (ty_ren (up_ren (fun k => 3 + k)) C) (var 2) (papp (var 1) (dvar 0)) (var 0).

(** The substitution that sends the variable to [x], the branches to
    the entries [3] and [2] of [cs1env], and the rest to [tau] at the
    stage [ζ], past the four entries of [cs1env]. *)
Definition s1sub (x : tm) (zeta : stage) (tau : nat -> tm) : nat -> tm :=
  scons x (scons (var 3) (scons (var 2) (s1line_rest zeta tau))).

Lemma s1var_subst x zeta tau C :
  tm_subst (s1sub x zeta tau) (s1var C) =
  s1ind (ty_subst (up (s1line_rest zeta tau)) C) (var 2) (papp (var 3) (dvar 0)) x.
Proof.
  unfold s1var; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** * The motives of [s1ind_comt] *)

Lemma s1var_motive d tau C :
  ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau) C)) =
  ty_subst (up (s1line_rest d tau)) (ty_dsubst d C).
Proof.
  rewrite ty_dsubst_subst, ty_ren_subst; apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold s1line_rest; rewrite !tm_dsubst_ren, !tm_ren_comp; apply tm_ren_ext; intros n; reflexivity.
Qed.

(** The motive at the tube, at the line's dimensions. *)
Lemma s1var_motive_line zeta d tau C :
  ty_dsubst zeta (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau) C))) =
  ty_subst (up (s1line_rest (dcomp zeta d) tau)) (ty_dsubst (dcomp zeta d) C).
Proof.
  rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_subst, ty_dsubst_comp.
  apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold s1line_rest; rewrite !tm_dsubst_ren, !tm_ren_comp, tm_dsubst_comp.
  apply tm_ren_ext; intros n; reflexivity.
Qed.

(** * The types of the instances *)

Lemma s1var_ty x z tau0 C0 :
  ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)) =
  ty_subst (scons x (s1line_rest z tau0)) (ty_dsubst z C0).
Proof. rewrite ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity. Qed.

(** The type at the base, at the line's dimensions [dcomp dshift d],
    read at a point of the line, where those read [d]. *)
Lemma s1var_ty_base e d C0 tau0 : (forall n, dsubst (dscons e dvar) (dcomp dshift d n) = d n) ->
  ty_dsubst (dscons e dvar) (ty_subst (scons (var 0) (s1line_rest (dcomp dshift d) tau0))
    (ty_dsubst (dcomp dshift d) C0)) =
  ty_subst (scons (var 0) (s1line_rest d tau0)) (ty_dsubst d C0).
Proof.
  intros Q; rewrite ty_dsubst_subst, ty_dsubst_comp.
  rewrite (ty_dsubst_ext _ _ _ Q); apply ty_subst_ext; intros [| k]; [reflexivity |].
  unfold s1line_rest; cbn; rewrite tm_dsubst_ren, tm_dsubst_comp; f_equal; apply tm_dsubst_ext, Q.
Qed.

(** An instance and its type under a substitution of dimensions [e],
    the dimensions [z] moved to any [z'] equal to them after [e]. *)
Lemma s1var_dsubst_seq e z z' x C0 tau0 : seq (dcomp e z) z' ->
  tm_dsubst e (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0))) =
  tm_subst (s1sub (tm_dsubst e x) z' tau0) (s1var (ty_dsubst z' C0)).
Proof.
  intros Q; rewrite !s1var_subst; cbn [tm_dsubst]; f_equal.
  rewrite ty_dsubst_subst, ty_dsubst_comp, (ty_dsubst_ext _ _ _ Q); apply ty_subst_ext; intros [| k]; [reflexivity |].
  unfold s1line_rest; cbn; rewrite !tm_dsubst_ren, !tm_dsubst_comp; erewrite tm_dsubst_ext; [reflexivity | exact Q].
Qed.

Lemma s1var_ty_dsubst_seq e z z' x C0 tau0 : seq (dcomp e z) z' ->
  ty_dsubst e (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0))) =
  ty_subst (scons (tm_dsubst e x) (s1sub (tm_dsubst e x) z' tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z' C0)).
Proof.
  intros Q; rewrite !s1var_ty, ty_dsubst_subst, ty_dsubst_comp, (ty_dsubst_ext _ _ _ Q).
  apply ty_subst_ext; intros [| k]; [reflexivity |].
  unfold s1line_rest; cbn; rewrite !tm_dsubst_ren, !tm_dsubst_comp; erewrite tm_dsubst_ext; [reflexivity | exact Q].
Qed.

(** The instance at the base, at the line's dimensions. *)
Lemma s1var_base_dshift d C0 tau0 :
  tm_dsubst dshift (tm_subst (s1sub (var 0) d tau0) (s1var (ty_dsubst d C0))) =
  tm_subst (s1sub (var 0) (dcomp dshift d) tau0) (s1var (ty_dsubst (dcomp dshift d) C0)).
Proof. exact (s1var_dsubst_seq _ _ _ (var 0) _ _ (fun n => eq_refl)). Qed.

(** * The two [s1ind]s as instances *)

Section Inst.

Variables (C : ty) (d : stage) (tau : nat -> tm).

Local Notation Cr := (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau) C))).

(** The [s1ind] at the base of [s1ind_comt]. *)
Lemma s1var_base :
  s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0) = tm_subst (s1sub (var 0) d tau) (s1var (ty_dsubst d C)).
Proof. rewrite s1var_subst, s1var_motive; reflexivity. Qed.

(** The [s1ind] along the tube of [s1ind_comt], whose dimension [0] is
    the line's. *)
Lemma s1var_tube :
  s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0)))
    (papp (var 1) (dvar 0)) =
  tm_subst (s1sub (papp (var 1) (dvar 0)) (dcomp dshift d) tau) (s1var (ty_dsubst (dcomp dshift d) C)).
Proof. rewrite s1var_subst; unfold ty_dshift; rewrite s1var_motive_line; reflexivity. Qed.

End Inst.

(** * The rests at the base's stage *)

Section Rest.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
(** The scrutinee [X], and the other side by its tube [T'] and base
    [B'], as in NbeS1indLine.v. *)
Variables (X T' B' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl)
  (Rl' : creg wl').

Local Notation d := (dcomp sigma delta).

Let Q : seq d (dcomp dvar d) := seq_sym _ _ (dcomp_id_l d).

(** The hypotheses at the base's stage [dvar], where [s1ind_comt] is
    evaluated, with the motive at [σ ∘ δ]. *)
Lemma s1var_sat : Instances.sat dvar (map (csubst d) phi).
Proof. apply InstanceLaws.sat_map_csubst, (InstanceLaws.sat_seq _ _ _ Q), Instances.sat_comp, Hs. Qed.

Lemma s1var_rest_sub :
  csub_per (dctx d Gamma) dvar (s1line_rest d tau) (cs1env X wb wl (cenv_shift sigma rho))
    (s1line_rest d tau') (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Proof.
  assert (G1 : cereg (cenv_shift sigma rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift sigma rho')) by apply cereg_shift, G'.
  exact (csub_per_cs1env _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' (proj1 (creg_tube_base _ RX))
    (proj2 (creg_tube_base _ RX)) RT' RB' Rb Rb' Rl Rl'
    (csub_per_dsubst Gamma d dvar d tau _ tau' _ G1 G1' Q (csem_shift phi _ _ _ _ _ _ sigma HG Hs G G' E))).
Qed.

End Rest.
