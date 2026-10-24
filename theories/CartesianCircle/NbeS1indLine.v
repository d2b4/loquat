(** The line of C3's [s1ind_com] at a stuck composition in the circle,
    as [s1ind_comt] reads it (S1indReadings.v): the motive at the
    filler of the scrutinee's tube and base, under their environment
    ([cs1env], NbeHcomS1ind.v). The line is the motive under a
    substitution that sends its variable to the filler and the rest
    of the context, past the four entries of that environment, to the
    terms of the motive's substitution at the line's dimensions. For
    two scrutinees related by [cs1], the two substitutions are related
    at every point of the line, so the line is semantically equal to
    the other side's at every point, by the motive's [csv], and Kan
    against it, by the motive's [ckanv] (NbeKanLineEq.v), at the
    scrutinee's stage and, under the environments shifted to it, at
    every later one ([s1line_kan_at]). A related
    substitution stays related past the four entries of [cs1env], at
    one stage and at every point of a line ([csub_per_cs1env],
    [csub_per_line_cs1env]).

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), with the filler
    related along its line by C3's NbeFillS1.v and the substitution's
    tail moved along the line as C3's NbeKanLine.v moves it
    ([csub_per_line_wk]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFillS1, CartesianCircle.NbeKanLineEq,
    CartesianCircle.NbeKanLine, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeValidSubst, CartesianCircle.NbeSemEquiv,
    CartesianCircle.SubstLaws, CartesianCircle.ContextLaws,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianCircle Require Export NbeFillS1 NbeKanLineEq.
From Loquat.CartesianCircle Require Import NbeKanLine NbeSemPath NbeValidSubst NbeSemEquiv SubstLaws ContextLaws.

(** * Substitutions past the entries of [cs1env] *)

(** A substitution related at [Γ] stays related past the four entries
    of [cs1env]. *)
Lemma csub_per_cs1env Gamma D tau R tau' R' X X' wb wb' wl wl' : cereg R -> cereg R' ->
  creg X -> creg X' -> creg wb -> creg wb' -> creg wl -> creg wl' ->
  csub_per Gamma D tau R tau' R' ->
  csub_per Gamma D (fun k => tm_ren (fun j => 4 + j) (tau k)) (cs1env X wb wl R)
    (fun k => tm_ren (fun j => 4 + j) (tau' k)) (cs1env X' wb' wl' R').
Proof.
  intros G G' RX RX' Rb Rb' Rl Rl' B.
  pose proof (cereg_ccons _ _ Rl G) as C1. pose proof (cereg_ccons _ _ Rl' G') as C1'.
  pose proof (cereg_ccons _ _ Rb C1) as C2. pose proof (cereg_ccons _ _ Rb' C1') as C2'.
  pose proof (cereg_ccons _ _ (creg_cs1tube _ RX) C2) as C3.
  pose proof (cereg_ccons _ _ (creg_cs1tube _ RX') C2') as C3'.
  pose proof (csub_per_wk _ _ _ _ _ _ wl wl' G G' Rl Rl' B) as B1.
  pose proof (csub_per_wk _ _ _ _ _ _ wb wb' C1 C1' Rb Rb' B1) as B2.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C2 C2' (creg_cs1tube _ RX) (creg_cs1tube _ RX') B2) as B3.
  pose proof (csub_per_wk _ _ _ _ _ _ _ _ C3 C3' (proj2 (creg_tube_base _ RX)) (proj2 (creg_tube_base _ RX'))
    B3) as B4.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B4); intros k; rewrite !tm_ren_comp; reflexivity.
Qed.

(** And at every point of a line. *)
Lemma csub_per_line_cs1env Gamma D tau R tau' R' X X' wb wb' wl wl' : cereg R -> cereg R' ->
  creg X -> creg X' -> creg wb -> creg wb' -> creg wl -> creg wl' ->
  (forall s x, csub_per Gamma (dscons x (dcomp s D)) tau (cenv_shift s R) tau' (cenv_shift s R')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s D)) (fun k => tm_ren (fun j => 4 + j) (tau k))
    (cenv_shift s (cs1env X wb wl R)) (fun k => tm_ren (fun j => 4 + j) (tau' k))
    (cenv_shift s (cs1env X' wb' wl' R')).
Proof.
  intros G G' RX RX' Rb Rb' Rl Rl' B s x.
  pose proof (cereg_ccons _ _ Rl G) as C1. pose proof (cereg_ccons _ _ Rl' G') as C1'.
  pose proof (cereg_ccons _ _ Rb C1) as C2. pose proof (cereg_ccons _ _ Rb' C1') as C2'.
  pose proof (cereg_ccons _ _ (creg_cs1tube _ RX) C2) as C3.
  pose proof (cereg_ccons _ _ (creg_cs1tube _ RX') C2') as C3'.
  pose proof (csub_per_line_wk _ _ _ _ _ _ wl wl' G G' Rl Rl' B) as B1.
  pose proof (csub_per_line_wk _ _ _ _ _ _ wb wb' C1 C1' Rb Rb' B1) as B2.
  pose proof (csub_per_line_wk _ _ _ _ _ _ _ _ C2 C2' (creg_cs1tube _ RX) (creg_cs1tube _ RX') B2) as B3.
  pose proof (csub_per_line_wk _ _ _ _ _ _ _ _ C3 C3' (proj2 (creg_tube_base _ RX))
    (proj2 (creg_tube_base _ RX')) B3) as B4.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (B4 s x)); intros k; rewrite !tm_ren_comp; reflexivity.
Qed.

Section Line.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

(** The line's dimensions: the stage [σ ∘ δ] of the scrutinee, past
    the direction of the line. *)
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).

(** The tail of the line's substitution: the motive's substitution at
    the line's dimensions, past the four entries of [cs1env]. *)
Definition s1line_rest (zeta0 : stage) (tau0 : nat -> tm) : nat -> tm :=
  fun k => tm_ren (fun j => 4 + j) (tm_dsubst zeta0 (tau0 k)).

Variables (X X' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RX' : creg X') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl').

Let RT' := proj1 (creg_tube_base _ RX'). Let RB' := proj2 (creg_tube_base _ RX').

Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1env X' wb' wl' (cenv_shift sigma rho')).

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
    apply csub_per_shift; [exact G1 | exact G1' |]; apply csub_per_shift; assumption. }
  exact (csub_per_line_cs1env _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' RX RX' Rb Rb' Rl Rl' B s x).
Qed.

Variables (r r' : dim) (a a' : cof).
Hypotheses (S1 : cs1 X X') (H : chcom X r r' a) (H' : chcom X' r r' a').

Let PS := s1parts_cs1 _ _ _ _ _ _ S1 H H'.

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
Proof. apply cereg_cs1env; [assumption.. | apply cereg_shift, G']. Qed.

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

(** The two lines are equal at every point. *)
Theorem s1line_teq C C' : csv phi (TS1 :: Gamma) C C' -> forall s y,
  cteq (L C tau F) (cenv_shift s env) (dscons y (dcomp s dvar))
    (L C' tau' F') (cenv_shift s env') (dscons y (dcomp s dvar)).
Proof.
  intros K s y; rewrite !s1line_eq.
  apply (proj2 (K zeta)); [apply s1line_sat | apply cereg_shift, E1 | apply cereg_shift, E1' | apply s1line_sub].
Qed.

(** The two lines are Kan against each other. *)
Theorem s1line_kan C C' : ckanv phi (TS1 :: Gamma) C C' ->
  ckan_at (L C tau F) (L C' tau' F') env env' dvar.
Proof.
  intros K; rewrite !s1line_eq.
  apply (K zeta); [exact E1 | exact E1' | apply s1line_sat | apply s1line_sub].
Qed.

(** The same at every stage [t], under the environments shifted to
    it, for the laws at the target where the cofibration holds and
    along a trivial direction at the later stages. *)
Theorem s1line_kan_at C C' : ckanv phi (TS1 :: Gamma) C C' -> forall t,
  ckan_at (L C tau F) (L C' tau' F') (cenv_shift t env) (cenv_shift t env') (dcomp t dvar).
Proof.
  intros K t; rewrite !s1line_eq.
  assert (Q : forall s x, seq (dscons x (dcomp (dcomp s t) dvar)) (dscons x (dcomp s (dcomp t dvar))))
    by (intros s x [| n]; reflexivity).
  apply (K zeta); [apply cereg_shift, E1 | apply cereg_shift, E1' | |]; intros s x.
  - exact (InstanceLaws.sat_seq _ _ _ (Q s x) (s1line_sat (dcomp s t) x)).
  - refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp s t _ E1))
      (ceenv_sym _ _ (ceenv_shift_comp s t _ E1')) (Q s x) (s1line_sub (dcomp s t) x));
      repeat apply cereg_shift; assumption.
Qed.

End Line.
