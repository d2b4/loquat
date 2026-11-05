(** C4's composition [s1ind_comt] (NbeHcomS1ind.v) at a stage where
    the scrutinee reads a stuck composition in the circle, against
    another side given by its tube, base and cofibration, related as
    [s1parts] asks (NbeFillS1.v), as two scrutinees related by [s1per]
    are ([s1parts_s1per]): the types at
    which NbeS1indCom.v relates the instances of [s1var] (NbeS1indVar.v)
    matched to its line's by the motive's [csv]. At the tube, where the
    cofibration holds, through the other side's line, the head by the
    filler's relation to the tube (NbeFillS1.v); at the source, through
    the other side's base at the line's dimensions, the head by the
    filler's relation to the base, moved to the base's stage by its
    substitution of dimensions; and the types of the two instances at
    the base, whose variables are the two bases.

    Source: Written here, following C3's NbeS1indComTy.v
    (CartesianCircle), unchanged but for C4's levels: each type equality
    holds at a level of the motive's judgment, stated by an existential
    (part (n3d8d4b4b) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indVar, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeLineInstance, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeSemJudg, CartesianUniverses.NbeHeadAt,
    CartesianUniverses.NbeSbS1, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeSemS1, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indVar.
From Loquat.CartesianUniverses Require Import NbeKanFill NbeLineInstance NbeSubstWk NbeSemJudg NbeHeadAt NbeSbS1 NbeRegular NbeCofReadings
  NbeCtx NbeSemS1 SubstLaws SyntaxLaws.

Section ComTy.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
(** The scrutinee [X], and the other side by its tube [T'] and base
    [B']. *)
Variables (X T' B' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl)
  (Rl' : creg wl').
Variables (r : dim) (a a' : cof).
Hypotheses (PS : s1parts X r a T' B' a').

(** The scrutinee's stage, the line's dimensions, the environments of
    [s1ind_comt], its tube and filler, the types of the instances of
    [s1var] at [x] and [z], and the line. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; try assumption; apply cereg_shift, G'. Qed.

Let RL s x := s1line_rest_sub phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' s x.

(** * The types matched to the line's *)

(** Along the tube, where the cofibration holds, the line is equal to
    the type of the tube's instance, through the other side's. *)
Lemma s1v_com_teq_tube s x : Semantics.sat (dcomp s dvar) a -> exists l,
  cteq l (L C tau F) (cenv_shift s env) (dscons x (dcomp s dvar))
    (T tube zeta tau C) (cenv_shift s env) (dscons x (dcomp s dvar)).
Proof.
  intros Ha.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  assert (Es' : cereg (cenv_shift s env')) by apply cereg_shift, E1'.
  rewrite s1line_eq, s1var_ty.
  destruct (HC zeta) as (_ & l & Kl); exists l.
  apply (cteq_trans l _ _ _ (ty_subst (scons tube (s1line_rest zeta tau')) (ty_dsubst zeta C'))
    (cenv_shift s env') (dscons x (dcomp s dvar))); [exact Es | exact Es' | exact Es | |].
  - apply Kl; [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [apply RL |].
    exact (proj1 (proj2 (fill_s1 _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      RX RT' RB' Rb Rb' Rl Rl' PS s x)) Ha).
  - apply (cteq_sym l); [exact Es | exact Es' |].
    apply Kl; [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [apply RL |].
    exact (fill_s1_tube _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      RX RT' RB' Rb Rb' Rl Rl' PS s x Ha).
Qed.

(** At the source, the line is equal to the other side's base at the
    line's dimensions, the filler there related to the base. *)
Lemma s1v_com_teq_base : exists l,
  cteq l (L C tau F) env (dscons (dsubst dvar r) dvar)
    (ty_subst (scons (var 0) (s1line_rest zeta tau')) (ty_dsubst zeta C')) env' (dscons (dsubst dvar r) dvar).
Proof.
  rewrite s1line_eq; destruct (HC zeta) as (_ & l & Kl); exists l.
  apply cteq_line_dvar; [exact E1 | exact E1' |].
  apply Kl; [apply s1line_sat, Hs | apply cereg_shift, E1 | apply cereg_shift, E1' |].
  split; [apply RL |].
  assert (Q : dsubst (dcomp dvar dvar) r = dsubst dvar r) by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
  pose proof (proj2 (proj2 (fill_s1 _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (cereg_shift sigma _ G')
    RX RT' RB' Rb Rb' Rl Rl' PS dvar (dsubst dvar r))) Q) as P.
  apply (cper_r_ccof _ _ _ _ (comp_shift dvar (ceval (var 0) env' dvar)));
    [apply cereg_shift, E1 | apply creg_eval, cereg_shift, E1' | | exact P].
  eapply ccof_trans; [apply ccof_shift, ccof_var, E1' | apply ccof_sym, (ccof_var 0 _ _ (cereg_shift _ _ E1'))].
Qed.

(** The types of the two instances at the base are equal, their
    variables the two bases. *)
Lemma s1v_com_teq_var : exists l,
  cteq l (T (var 0) d tau C) env dvar (ty_subst (scons (var 0) (s1line_rest d tau')) (ty_dsubst d C')) env' dvar.
Proof.
  rewrite s1var_ty; destruct (HC d) as (_ & l & Kl); exists l.
  apply Kl; [apply s1var_sat, Hs | exact E1 | exact E1' |].
  split; [exact (s1var_rest_sub _ _ _ _ _ _ _ _ HG Hs G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl') |].
  apply (cper_l_ccof _ _ _ (chbase X)); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 0 _ _ E1) |].
  apply (cper_r_ccof _ _ _ _ B'); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 0 _ _ E1') |].
  apply (proj2 (cper_s1_iff _ _ _ _ E1)); split; [exact (proj2 (creg_tube_base _ RX)) | split; [exact RB' |]].
  exact (proj1 (proj2 (proj2 PS))).
Qed.

End ComTy.
