(** The line of C4's [s1ind_com] at a stuck composition in the circle,
    as [s1ind_comt] reads it (NbeHcomS1ind.v): the motive at the
    filler of the scrutinee's tube and base, under their environment
    ([cs1env], NbeHcomS1ind.v). The line is the motive under a
    substitution that sends its variable to the filler and the rest
    of the context, past the four entries of that environment, to the
    terms of the motive's substitution at the line's dimensions. For a
    scrutinee and another side given by its tube, base and cofibration,
    related as [s1parts] asks (NbeFillS1.v), as two scrutinees related
    by [s1per] are, the two substitutions are related
    at every point of the line, so the line is semantically equal to
    the other side's at every point, by the motive's [csv], and Kan
    against it, by the motive's [ckanv] (NbeKanLineEq.v), at the
    scrutinee's stage and, under the environments shifted to it, at
    every later one ([s1line_kan_at]). A related
    substitution stays related past the four entries of [cs1envp], at
    one stage and at every point of a line ([csub_per_cs1env],
    [csub_per_line_cs1env]).

    Source: Written here, following C3's NbeS1indLine.v (CartesianCircle),
    unchanged but for C4's levels: the two lines are equal at the level
    of the motive's judgment at the line's dimensions ([s1line_teq]),
    and Kan at every level (part (n3d8d4b4b) of C4's Norm,
    docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFillS1, CartesianUniverses.NbeKanLineEq,
    CartesianUniverses.NbeKanLine, CartesianUniverses.NbeHeadAt,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeCsemSubst,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeRegular, CartesianUniverses.SubstLaws,
    CartesianUniverses.ContextLaws, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeFillS1 NbeKanLineEq.
From Loquat.CartesianUniverses Require Import NbeKanLine NbeHeadAt NbeSemEquiv NbeSemJudg NbeSubstWk NbeCsemSubst NbeSemDsubst NbeSbS1 NbeRegular SubstLaws
  ContextLaws.

(** * Substitutions past the entries of [cs1env] *)

(** A substitution related at [Γ] stays related past the four entries
    of [cs1env]. *)
Lemma csub_per_cs1env Gamma D tau R tau' R' t u t' u' wb wb' wl wl' : cereg R -> cereg R' ->
  creg t -> creg u -> creg t' -> creg u' -> creg wb -> creg wb' -> creg wl -> creg wl' ->
  csub_per Gamma D tau R tau' R' ->
  csub_per Gamma D (fun k => tm_ren (fun j => 4 + j) (tau k)) (cs1envp t u wb wl R)
    (fun k => tm_ren (fun j => 4 + j) (tau' k)) (cs1envp t' u' wb' wl' R').
Proof.
  intros G G' Rt Ru Rt' Ru' Rb Rb' Rl Rl' B.
  pose proof (cereg_ccons _ _ Rl G) as C1. pose proof (cereg_ccons _ _ Rl' G') as C1'.
  pose proof (cereg_ccons _ _ Rb C1) as C2. pose proof (cereg_ccons _ _ Rb' C1') as C2'.
  pose proof (cereg_ccons _ _ (creg_vtube _ Rt) C2) as C3.
  pose proof (cereg_ccons _ _ (creg_vtube _ Rt') C2') as C3'.
  pose proof (csub_per_wk _ _ _ _ _ _ wl wl' G G' Rl Rl' B) as B1.
  pose proof (csub_per_wk _ _ _ _ _ _ wb wb' C1 C1' Rb Rb' B1) as B2.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C2 C2' (creg_vtube _ Rt) (creg_vtube _ Rt') B2) as B3.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C3 C3' Ru Ru' B3) as B4.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B4); intros k; rewrite !tm_ren_comp; reflexivity.
Qed.

(** And at every point of a line. *)
Lemma csub_per_line_cs1env Gamma D tau R tau' R' t u t' u' wb wb' wl wl' : cereg R -> cereg R' ->
  creg t -> creg u -> creg t' -> creg u' -> creg wb -> creg wb' -> creg wl -> creg wl' ->
  (forall s x, csub_per Gamma (dscons x (dcomp s D)) tau (cenv_shift s R) tau' (cenv_shift s R')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s D)) (fun k => tm_ren (fun j => 4 + j) (tau k))
    (cenv_shift s (cs1envp t u wb wl R)) (fun k => tm_ren (fun j => 4 + j) (tau' k))
    (cenv_shift s (cs1envp t' u' wb' wl' R')).
Proof.
  intros G G' Rt Ru Rt' Ru' Rb Rb' Rl Rl' B s x.
  pose proof (cereg_ccons _ _ Rl G) as C1. pose proof (cereg_ccons _ _ Rl' G') as C1'.
  pose proof (cereg_ccons _ _ Rb C1) as C2. pose proof (cereg_ccons _ _ Rb' C1') as C2'.
  pose proof (cereg_ccons _ _ (creg_vtube _ Rt) C2) as C3.
  pose proof (cereg_ccons _ _ (creg_vtube _ Rt') C2') as C3'.
  pose proof (csub_per_line_wk _ _ _ _ _ _ wl wl' G G' Rl Rl' B) as B1.
  pose proof (csub_per_line_wk _ _ _ _ _ _ wb wb' C1 C1' Rb Rb' B1) as B2.
  pose proof (csub_per_line_wk _ _ _ _ _ _ _ _ C2 C2' (creg_vtube _ Rt) (creg_vtube _ Rt') B2) as B3.
  pose proof (csub_per_line_wk _ _ _ _ _ _ _ _ C3 C3' Ru Ru' B3) as B4.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (B4 s x)); intros k; rewrite !tm_ren_comp; reflexivity.
Qed.

Section Line.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

(** The line's dimensions: the stage [σ ∘ δ] of the scrutinee, past
    the direction of the line. *)
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).

(** The tail of the line's substitution: the motive's substitution at
    the line's dimensions, past the four entries of [cs1env]. *)
Definition s1line_rest (zeta0 : stage) (tau0 : nat -> tm) : nat -> tm :=
  fun k => tm_ren (fun j => 4 + j) (tm_dsubst zeta0 (tau0 k)).

(** The scrutinee [X], and the other side by its tube [T'] and base
    [B']. *)
Variables (X T' B' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl)
  (Rl' : creg wl').

Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).

(** At the point [x] of the line, at the stage [s], the line's
    dimensions read the scrutinee's stage. *)
Lemma s1line_seq s x : seq (dcomp s (dcomp sigma delta)) (dcomp (dscons x (dcomp s dvar)) zeta).
Proof. intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity. Qed.

Lemma s1line_sat s x : Instances.sat (dscons x (dcomp s dvar)) (map (csubst zeta) phi).
Proof.
  apply InstanceLaws.sat_map_csubst, (InstanceLaws.sat_seq _ _ _ (s1line_seq s x)), Instances.sat_comp, Instances.sat_comp, Hs.
Qed.

(** The tails related at every point of the line. *)
Lemma s1line_rest_sub s x :
  csub_per (dctx zeta Gamma) (dscons x (dcomp s dvar)) (s1line_rest zeta tau) (cenv_shift s env)
    (s1line_rest zeta tau') (cenv_shift s env').
Proof.
  assert (G1 : cereg (cenv_shift sigma rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift sigma rho')) by apply cereg_shift, G'.
  assert (B : forall s x, csub_per (dctx zeta Gamma) (dscons x (dcomp s dvar))
    (fun k => tm_dsubst zeta (tau k)) (cenv_shift s (cenv_shift sigma rho))
    (fun k => tm_dsubst zeta (tau' k)) (cenv_shift s (cenv_shift sigma rho'))).
  { intros s0 x0; apply (csub_per_dsubst Gamma (dcomp s0 (dcomp sigma delta)));
      [apply cereg_shift, G1 | apply cereg_shift, G1' | apply s1line_seq |].
    apply (csem_shift phi); [exact HG | apply Instances.sat_comp, Hs | exact G1 | exact G1' |].
    apply (csem_shift phi); assumption. }
  exact (csub_per_line_cs1env _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' (proj1 (creg_tube_base _ RX))
    (proj2 (creg_tube_base _ RX)) RT' RB' Rb Rb' Rl Rl' B s x).
Qed.

Variables (r : dim) (a a' : cof).
Hypotheses (PS : s1parts X r a T' B' a').

Local Notation F := (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)).
Local Notation F' := (fill TS1 r a' (papp (var 1) (dvar 0)) (var 0)).

(** The line of [s1ind_comt] is the motive under the line's
    substitution. *)
Lemma s1line_eq C0 tau0 F0 :
  ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))
  = ty_subst (scons F0 (s1line_rest zeta tau0)) (ty_dsubst zeta C0).
Proof.
  unfold ty_subst1, ty_dshift.
  rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_subst, ty_subst_comp, ty_dsubst_comp.
  apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold s1line_rest; rewrite !tm_dsubst_ren, !tm_ren_comp, tm_subst_ren, tm_dsubst_comp, <- tm_subst_var_ren.
  apply tm_subst_ext; intros n; reflexivity.
Qed.

Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Let E1 : cereg env.
Proof. apply cereg_cs1env; [assumption.. | apply cereg_shift, G]. Qed.

Let E1' : cereg env'.
Proof. apply cereg_cs1envp; [assumption.. | apply cereg_shift, G']. Qed.

(** The line's substitutions related at every point of the line, the
    head by the filler's relation (NbeFillS1.v). *)
Lemma s1line_sub s y :
  csub_per (TS1 :: dctx zeta Gamma) (dscons y (dcomp s dvar)) (scons F (s1line_rest zeta tau))
    (cenv_shift s env) (scons F' (s1line_rest zeta tau')) (cenv_shift s env').
Proof.
  split; [apply s1line_rest_sub |].
  exact (proj1 (fill_s1 X wb wl _ _ wb' wl' (cenv_shift sigma rho) (cenv_shift sigma rho') r a a'
    (cereg_shift _ _ G) (cereg_shift _ _ G') RX RT' RB' Rb Rb' Rl Rl' PS s y)).
Qed.

(** * The line *)

(** The two lines are equal at every point, at a level of the motive's
    judgment at the line's dimensions. *)
Theorem s1line_teq C C' : csv phi (TS1 :: Gamma) C C' -> exists l, forall s y,
  cteq l (L C tau F) (cenv_shift s env) (dscons y (dcomp s dvar))
    (L C' tau' F') (cenv_shift s env') (dscons y (dcomp s dvar)).
Proof.
  intros K; destruct (K zeta) as (_ & l & Kl); exists l; intros s y; rewrite !s1line_eq.
  apply Kl; [apply s1line_sat | apply cereg_shift, E1 | apply cereg_shift, E1' | apply s1line_sub].
Qed.

(** The two lines are Kan against each other. *)
Theorem s1line_kan l C C' : ckanv phi (TS1 :: Gamma) C C' ->
  ckan_at l (L C tau F) (L C' tau' F') env env' dvar.
Proof.
  intros K; rewrite !s1line_eq.
  apply (K zeta l); [exact E1 | exact E1' | apply s1line_sat | apply s1line_sub].
Qed.

(** The same at every stage [t], under the environments shifted to
    it, for the laws at the target where the cofibration holds and
    along a trivial direction at the later stages. *)
Theorem s1line_kan_at l C C' : ckanv phi (TS1 :: Gamma) C C' -> forall t,
  ckan_at l (L C tau F) (L C' tau' F') (cenv_shift t env) (cenv_shift t env') (dcomp t dvar).
Proof.
  intros K t; rewrite !s1line_eq.
  assert (Q : forall s x, seq (dscons x (dcomp (dcomp s t) dvar)) (dscons x (dcomp s (dcomp t dvar))))
    by (intros s x [| n]; reflexivity).
  apply (K zeta l); [apply cereg_shift, E1 | apply cereg_shift, E1' | |]; intros s x.
  - exact (InstanceLaws.sat_seq _ _ _ (Q s x) (s1line_sat (dcomp s t) x)).
  - refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp s t _ E1))
      (ceenv_sym _ _ (ceenv_shift_comp s t _ E1')) (Q s x) (s1line_sub (dcomp s t) x));
      repeat apply cereg_shift; assumption.
Qed.

End Line.
