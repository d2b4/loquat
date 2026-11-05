(** The line of C4's [s1ind_comt] at a stuck composition in the
    circle (NbeS1indLine.v) against the line of a term [s1ind_com]
    whose filler is given by terms, read in an environment past the
    four entries of [cs1envp] that those terms do not read, as the
    rule [E_s1ind_com] reads its right side: the two lines'
    substitutions are related at every point of the line, the fillers
    by NbeKanFill.v's [fill_kan] at the circle, the tails as in
    NbeS1indLine.v, so the lines are equal at every point by the
    motive's [csv] and Kan against each other by its [ckanv], at the
    scrutinee's stage and at every later one.

    Source: Written here, following C3's NbeS1indTermLine.v (CartesianCircle),
    unchanged but for C4's levels: the two lines are equal at the level
    of the motive's judgment at the line's dimensions ([s1tline_teq]),
    and Kan at every level
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indLine,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeKanS1,
    CartesianUniverses.NbeSemPath, CartesianUniverses.ContextLaws,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeS1indLine.
From Loquat.CartesianUniverses Require Import NbeKanFill NbeKanS1 NbeSemPath ContextLaws.

Section TermLine.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation zeta := (dcomp dshift (dcomp sigma delta)).

(** The scrutinee [X] of [cs1env], and an environment [cs1envp] whose
    four entries the term side does not read. *)
Variables (X T' B' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl)
  (Rl' : creg wl').

Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
(** The term side's filler by its tube [t] and base [u], read in the
    environment past its four entries, related to the scrutinee's tube
    and base as NbeKanFill.v's [fill_kan] asks. *)
Variables (r r1 : dim) (a a' : cof) (t u : tm).
Hypotheses (HG : csem_ctx phi Gamma) (Er : dsubst dvar r = dsubst dvar r1)
  (Ea : forall s, Semantics.sat (dcomp s dvar) a <-> Semantics.sat (dcomp s dvar) a')
  (Hb : cper TS1 env (dscons (dsubst dvar r) dvar) (ceval (var 0) env dvar) (ceval u env' dvar))
  (Ht : forall s x, Semantics.sat (dcomp s dvar) a ->
     cper TS1 (cenv_shift s env) (dscons x (dcomp s dvar)) (ctube tube env dvar s x) (ctube t env' dvar s x))
  (Htb : forall s, Semantics.sat (dcomp s dvar) a ->
     cper TS1 (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
       (ctube tube env dvar s (dsubst (dcomp s dvar) r)) (comp_shift s (ceval (var 0) env dvar))).

Local Notation F := (fill TS1 r a tube (var 0)).

Let E1 : cereg env.
Proof. apply cereg_cs1env; [assumption.. | apply cereg_shift, G]. Qed.

Let E1' : cereg env'.
Proof. apply cereg_cs1envp; [assumption.. | apply cereg_shift, G']. Qed.

(** * The line *)

(** The filler against the term side's at every point of the line. *)
Lemma s1tline_head s y :
  cper TS1 (cenv_shift s env) (dscons y (dcomp s dvar)) (ceval F (cenv_shift s env) (dscons y (dcomp s dvar)))
    (ceval (fill TS1 r1 a' t u) (cenv_shift s env') (dscons y (dcomp s dvar))).
Proof.
  refine (proj1 (fill_kan 0 TS1 TS1 r r1 a a' tube t (var 0) u env env' dvar E1 E1' Er Ea _ Hb Ht Htb _ s y)).
  - intros s0 x; exists s1_rel; apply teq_s1, releq_refl.
  - intros s0 y0; apply ckan_at_s1; apply cereg_shift; assumption.
Qed.

Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

(** The line's substitutions related at every point of the line, the
    tail by NbeS1indLine.v's [s1line_rest_sub]. *)
Lemma s1tline_sub s y :
  csub_per (TS1 :: dctx zeta Gamma) (dscons y (dcomp s dvar)) (scons F (s1line_rest zeta tau))
    (cenv_shift s env) (scons (fill TS1 r1 a' t u) (s1line_rest zeta tau')) (cenv_shift s env').
Proof. split; [eapply s1line_rest_sub; eassumption | apply s1tline_head]. Qed.

(** The two lines are equal at every point, Kan against each other,
    and Kan under the environments shifted to every later stage. *)
Theorem s1tline_teq C C' : csv phi (TS1 :: Gamma) C C' -> exists l, forall s y,
  cteq l (L C tau F) (cenv_shift s env) (dscons y (dcomp s dvar))
    (L C' tau' (fill TS1 r1 a' t u)) (cenv_shift s env') (dscons y (dcomp s dvar)).
Proof.
  intros K; destruct (K zeta) as (_ & l & Kl); exists l; intros s y; rewrite !s1line_eq.
  apply Kl; [eapply s1line_sat; exact Hs | apply cereg_shift, E1 | apply cereg_shift, E1' | apply s1tline_sub].
Qed.

Theorem s1tline_kan l C C' : ckanv phi (TS1 :: Gamma) C C' ->
  ckan_at l (L C tau F) (L C' tau' (fill TS1 r1 a' t u)) env env' dvar.
Proof.
  intros K; rewrite !s1line_eq.
  apply (K zeta l); [exact E1 | exact E1' | eapply s1line_sat; exact Hs | apply s1tline_sub].
Qed.

Theorem s1tline_kan_at l C C' : ckanv phi (TS1 :: Gamma) C C' -> forall t0,
  ckan_at l (L C tau F) (L C' tau' (fill TS1 r1 a' t u)) (cenv_shift t0 env) (cenv_shift t0 env') (dcomp t0 dvar).
Proof.
  intros K t0; rewrite !s1line_eq.
  assert (Q : forall s x, seq (dscons x (dcomp (dcomp s t0) dvar)) (dscons x (dcomp s (dcomp t0 dvar))))
    by (intros s x [| n]; reflexivity).
  apply (K zeta l); [apply cereg_shift, E1 | apply cereg_shift, E1' | |]; intros s x.
  - exact (InstanceLaws.sat_seq _ _ _ (Q s x) (s1line_sat _ _ _ Hs (dcomp s t0) x)).
  - refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp s t0 _ E1))
      (ceenv_sym _ _ (ceenv_shift_comp s t0 _ E1')) (Q s x) (s1tline_sub (dcomp s t0) x));
      repeat apply cereg_shift; assumption.
Qed.

End TermLine.
