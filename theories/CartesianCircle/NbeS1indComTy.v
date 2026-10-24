(** C3's composition [s1ind_comt] (S1indReadings.v) at a stage where
    both scrutinees read stuck compositions in the circle: the types at
    which NbeS1indCom.v relates the instances of [s1var] (NbeS1indVar.v)
    matched to its line's by the motive's [csv]. At the tube, where the
    cofibration holds, through the other side's line, the head by the
    filler's relation to the tube (NbeFillS1.v); at the source, through
    the other side's base at the line's dimensions, the head by the
    filler's relation to the base, moved to the base's stage by its
    substitution of dimensions; and the types of the two instances at
    the base, whose variables are the bases of the two compositions.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indLine.v, NbeS1indVar.v and NbeFillS1.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indVar, CartesianCircle.S1indReadings,
    CartesianCircle.NbeS1Agree, CartesianCircle.NbeCofinalGlue,
    CartesianCircle.NbeKanFill, CartesianCircle.NbeLineInstance,
    CartesianCircle.NbeSemPath, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeS1indVar.
From Loquat.CartesianCircle Require Import S1indReadings NbeS1Agree NbeCofinalGlue NbeKanFill NbeLineInstance
  NbeSemPath SubstLaws SyntaxLaws.

Section ComTy.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
Variables (X X' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RX' : creg X') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl').
Variables (r r' : dim) (a a' : cof).
Hypotheses (S1 : cs1 X X') (H : chcom X r r' a) (H' : chcom X' r r' a').
Let PS := s1parts_cs1 _ _ _ _ _ _ S1 H H'.
Let RT' := proj1 (creg_tube_base _ RX'). Let RB' := proj2 (creg_tube_base _ RX').

(** The scrutinee's stage, the line's dimensions, the environments of
    [s1ind_comt], its tube and filler, the types of the instances of
    [s1var] at [x] and [z], and the line. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1env X' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G'. Qed.

Let RL s x := s1line_rest_sub Gamma delta sigma tau tau' rho rho' G G' E X (chtube X') (chbase X') wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' s x.

(** * The types matched to the line's *)

(** Along the tube, where the cofibration holds, the line is equal to
    the type of the tube's instance, through the other side's. *)
Lemma s1v_com_teq_tube s x : Semantics.sat (dcomp s dvar) a ->
  cteq (L C tau F) (cenv_shift s env) (dscons x (dcomp s dvar))
    (T tube zeta tau C) (cenv_shift s env) (dscons x (dcomp s dvar)).
Proof.
  intros Ha.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  assert (Es' : cereg (cenv_shift s env')) by apply cereg_shift, E1'.
  rewrite s1line_eq, s1var_ty.
  apply (cteq_trans _ _ _ (ty_subst (scons tube (s1line_rest zeta tau')) (ty_dsubst zeta C'))
    (cenv_shift s env') (dscons x (dcomp s dvar))).
  - apply (proj2 (HC zeta)); [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [apply RL |].
    exact (proj1 (proj2 (fill_s1 _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      RX RT' RB' Rb Rb' Rl Rl' PS s x)) Ha).
  - apply cteq_sym, (proj2 (HC zeta)); [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [apply RL |].
    exact (fill_s1_tube _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      RX RT' RB' Rb Rb' Rl Rl' PS s x Ha).
Qed.

(** At the source, the line is equal to the other side's base at the
    line's dimensions, the filler there related to the base. *)
Lemma s1v_com_teq_base :
  cteq (L C tau F) env (dscons (dsubst dvar r) dvar)
    (ty_subst (scons (var 0) (s1line_rest zeta tau')) (ty_dsubst zeta C')) env' (dscons (dsubst dvar r) dvar).
Proof.
  rewrite s1line_eq; apply cteq_line_dvar; [exact E1 | exact E1' |].
  apply (proj2 (HC zeta)); [apply s1line_sat, Hs | apply cereg_shift, E1 | apply cereg_shift, E1' |].
  split; [apply RL |].
  assert (Q : dsubst (dcomp dvar dvar) r = dsubst dvar r) by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
  pose proof (proj2 (proj2 (fill_s1 _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (cereg_shift sigma _ G')
    RX RT' RB' Rb Rb' Rl Rl' PS dvar (dsubst dvar r))) Q) as P.
  apply (cper_r_ccof _ _ _ _ (comp_shift dvar (ceval (var 0) env' dvar)));
    [apply cereg_shift, E1 | apply creg_eval, cereg_shift, E1' | | exact P].
  eapply ccof_trans; [apply ccof_shift, ccof_var, E1' | apply ccof_sym, (ccof_var 0 _ _ (cereg_shift _ _ E1'))].
Qed.

(** The types of the two instances at the base are equal, their
    variables the bases of the two compositions. *)
Lemma s1v_com_teq_var :
  cteq (T (var 0) d tau C) env dvar (ty_subst (scons (var 0) (s1line_rest d tau')) (ty_dsubst d C')) env' dvar.
Proof.
  rewrite s1var_ty; apply (proj2 (HC d)); [apply s1var_sat, Hs | exact E1 | exact E1' |].
  split; [exact (s1var_rest_sub _ _ _ _ _ _ _ G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl') |].
  apply (cper_l_ccof _ _ _ (chbase X)); [exact E1 | apply creg_eval, E1 | apply ccof_sym, (ccof_var 0 _ _ E1) |].
  apply (cper_r_ccof _ _ _ _ (chbase X')); [exact E1 | apply creg_eval, E1' | apply ccof_sym, (ccof_var 0 _ _ E1') |].
  split; [exact (proj2 (creg_tube_base _ RX)) | split; [exact RB' |]].
  exact (proj1 (proj2 (proj2 (cs1_hcom_inv2 _ _ _ _ _ _ S1 H H')))).
Qed.

End ComTy.
