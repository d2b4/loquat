(** The two [s1ind]s inside C3's [s1ind_comt] (S1indReadings.v), at
    the scrutinee's base and along its tube, as instances of the
    [s1ind] of a variable, [s1var]: under a substitution ([s1sub])
    that sends the variable to the base, [var 0], or to the tube at
    the line's dimension, [papp (var 1) (dvar 0)], the branches at
    [loop] and at [base] to their entries of [cs1env] (NbeHcomS1ind.v),
    and the rest of the context to the motive's substitution at the
    stage, past those entries ([s1line_rest], NbeS1indLine.v). The
    rests of two such substitutions are related at the base's stage,
    as NbeS1indLine.v relates them along the tube's line. So the rule
    of [s1ind] at [base], at [loop] and at neutrals applies to the
    base and to the tube of a stuck composition with the scrutinee
    taken as a variable.

    The variable's instances are the terms of [s1ind_comt] themselves,
    not terms similar to them: the tube's scrutinee is read through
    [papp], two fuels after a variable bound to the tube would be, and
    the branch at [loop] is the eta-expansion [papp (var 3) (dvar 0)],
    which is not similar to the branch it expands.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), with the rests
    related as in C3's NbeS1indLine.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indLine, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeValidSubst, CartesianCircle.SubstLaws,
    CartesianCircle.ContextLaws, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianCircle Require Export NbeS1indLine.
From Loquat.CartesianCircle Require Import NbeSemPath NbeValidSubst SubstLaws ContextLaws.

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

(** A substitution related at [Γ] stays related past the four entries
    of [cs1env]. *)
Lemma csub_per_cs1env Gamma D tau R tau' R' X X' wb wb' wl wl' : cereg R -> cereg R' ->
  creg X -> creg X' -> creg wb -> creg wb' -> creg wl -> creg wl' ->
  csub_per Gamma D tau R tau' R' ->
  csub_per Gamma D (fun k => tm_ren (fun j => 4 + j) (tau k)) (cs1env X wb wl R)
    (fun k => tm_ren (fun j => 4 + j) (tau' k)) (cs1env X' wb' wl' R').
Proof.
  intros G G' RX RX' Rb Rb' Rl Rl' B.
  destruct (creg_tube_base _ RX) as ((Mt & Vt) & Ru). destruct (creg_tube_base _ RX') as ((Mt' & Vt') & Ru').
  assert (Rt : creg (fun m => vtube (chtube X m)))
    by (split; [intros m m' Hm; apply vle_vtube, Mt, Hm | intros m; apply vrel_tube, Vt]).
  assert (Rt' : creg (fun m => vtube (chtube X' m)))
    by (split; [intros m m' Hm; apply vle_vtube, Mt', Hm | intros m; apply vrel_tube, Vt']).
  pose proof (cereg_ccons _ _ Rl G) as C1. pose proof (cereg_ccons _ _ Rl' G') as C1'.
  pose proof (cereg_ccons _ _ Rb C1) as C2. pose proof (cereg_ccons _ _ Rb' C1') as C2'.
  pose proof (cereg_ccons _ _ Rt C2) as C3. pose proof (cereg_ccons _ _ Rt' C2') as C3'.
  pose proof (csub_per_wk _ _ _ _ _ _ wl wl' G G' Rl Rl' B) as B1.
  pose proof (csub_per_wk _ _ _ _ _ _ wb wb' C1 C1' Rb Rb' B1) as B2.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C2 C2' Rt Rt' B2) as B3.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C3 C3' Ru Ru' B3) as B4.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B4); intros k; rewrite !tm_ren_comp; reflexivity.
Qed.

Section Rest.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (X X' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RX' : creg X') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl').

Local Notation d := (dcomp sigma delta).

Let Q : seq d (dcomp dvar d).
Proof. intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity. Qed.

(** The hypotheses at the base's stage [dvar], where [s1ind_comt] is
    evaluated, with the motive at [σ ∘ δ]. *)
Lemma s1var_sat : Instances.sat dvar (map (csubst d) phi).
Proof. apply InstanceLaws.sat_map_csubst, (InstanceLaws.sat_seq _ _ _ Q), Instances.sat_comp, Hs. Qed.

Lemma s1var_rest_sub :
  csub_per (dctx d Gamma) dvar (s1line_rest d tau) (cs1env X wb wl (cenv_shift sigma rho))
    (s1line_rest d tau') (cs1env X' wb' wl' (cenv_shift sigma rho')).
Proof.
  assert (G1 : cereg (cenv_shift sigma rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift sigma rho')) by apply cereg_shift, G'.
  exact (csub_per_cs1env _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' RX RX' Rb Rb' Rl Rl'
    (csub_per_dsubst Gamma d dvar d tau _ tau' _ G1 G1' Q (csub_per_shift _ _ _ _ _ _ sigma G G' E))).
Qed.

End Rest.
