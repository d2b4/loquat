(** Composition at a decoding [TEl c] in C4's completeness model, stage
    by stage (C4's Norm, part (n3d8g6a), docs/plans/c4-norm.md): at a
    stage where the direction is trivial it reads, up to the fuel, its
    base; where the cofibration holds, its tube at the target; and
    elsewhere, where the code line reads a code at the identity stage,
    the composition at the abstraction of the code's decoding, whose
    slots are valued by the decoding's term parts, evaluated under the
    code's environment and read as paths along the line (Evaluation.v's
    [vcom_el], Abstraction.v's [ty_abs]); where it reads a neutral
    code, [vcom_el] at that neutral, the neutral composition of the
    readbacks of its tube and base, reflected at the decoding at the
    target ([rcof_com_el_ne], part (n3d8g6d1)). The Kan predicate at [TEl] (part (n3d8g6) of C4's
    Norm) reads its compositions through these.

    Source: Written here, after C4's NbeSplit.v ([rcof_branch]) and
    NbeKan.v ([ccof_com_glue_on]), which read a composition by the
    branch its evaluation takes at one fuel less; C3 has no universes.
    The readings move along the fuel by Fuel.v's [fuel_mono], and a
    reading at or below a code is a code with the same decoding
    ([rle_code_r], [rle_code_l]), and one above a normal form is that
    normal form ([rnf_le_inv]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAgree, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeSplit, CartesianUniverses.Fuel,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeAgree.
From Loquat.CartesianUniverses Require Import SyntaxLaws NbeBeta Fuel NbeSplit.
Import ListNotations.

(** * Composition at a decoding at one fuel *)

(** At a stage, composition at [TEl c] reads its base along a trivial
    direction, its tube at the target where the cofibration holds, and
    [vcom_el] of the code line elsewhere. *)
Lemma eval_com_el n c r r' a t b rho delta sigma :
  eval (S n) (com (TEl c) r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let rz := venv dshift (venv sigma rho) in
  let T := eval n t rz (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else vcom_el n (eval n c rz (dup d) dvar) c (venv sigma rho) d (dsubst d r) (dsubst d r')
         (csubst d a) T (vshift sigma (eval n b rho delta)).
Proof. reflexivity. Qed.

(** * Readings above and below a code *)

(** A reading above a code is a code with the same decoding, at a
    pointwise equal stage and a larger environment; one below it is
    [RBot] or such a code with a smaller environment. *)
Lemma rle_code_r A rh de x : rle (RCode A rh de) x ->
  exists rh' de', x = RCode A rh' de' /\ (forall i, de i = de' i) /\ env_le rh rh'.
Proof. destruct x; cbn; try contradiction; intros (-> & Hd & He); exists r, s; auto. Qed.

Lemma rle_code_l x A rh de : rle x (RCode A rh de) ->
  x = RBot \/ exists rh' de', x = RCode A rh' de' /\ (forall i, de' i = de i) /\ env_le rh' rh.
Proof.
  destruct x; cbn; intros H; first [left; reflexivity | contradiction | discriminate H |
    right; destruct H as (-> & Hd & He); exists r, s; auto].
Qed.

(** The only reading above a normal form is that normal form. *)
Lemma rnf_le_inv e x : rle (RNf e) x -> x = RNf e.
Proof. destruct x; cbn; intros H; try contradiction; try exact H. Qed.

(** The value that reads [RBot] everywhere is below every value. *)
Lemma vle_vbot v : vle vbot v.
Proof. intros s; exact I. Qed.

(** The tube of a path read as a computation. *)
Definition cvtube (c : comp) : comp := fun m => vtube (c m).

(** The path of a computation along the line is regular. *)
Lemma creg_cvtube c : creg c -> creg (cvtube c).
Proof.
  intros [M V]; split; [intros m m' Hm; apply vle_vtube, M, Hm | intros m; apply vrel_tube, V].
Qed.

(** The environment of a composition at the abstraction of a type: its
    base [b], its tube [T], and the paths along the line of the terms
    [P] that value the abstraction's slots, under [R]. *)
Definition abs_env (b T : comp) (P : list tm) (R : cenv) : cenv :=
  ccons b (ccons T (fun j => cvtube (ceval (nth j P abort) R dvar))).

Lemma cereg_abs_env b T P R : creg b -> creg T -> cereg R -> cereg (abs_env b T P R).
Proof.
  intros Rb RT GR; apply cereg_ccons; [exact Rb |]; apply cereg_ccons; [exact RT |].
  intros j; apply creg_cvtube, creg_eval, GR.
Qed.

(** * One composition at one stage *)

Section El.

Variables (c : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let L := fun m => ceval (com (TEl c) r r' a t b) rho delta m sigma.

Hypothesis (G : cereg rho).

(** Along a direction trivial at the stage, the composition reads its
    base. *)
Lemma rcof_com_el_base : dim_eqb (dsubst d r) (dsubst d r') = true ->
  rcof L (fun m => comp_shift sigma (ceval b rho delta) m dvar).
Proof.
  intros Hr; apply rcof_branch; [exact G |]; intros n; unfold ceval.
  rewrite eval_com_el; cbv zeta; fold d; rewrite Hr; reflexivity.
Qed.

(** Along a direction not trivial at the stage, where the cofibration
    holds there, the composition reads its tube at the target. *)
Lemma rcof_com_el_tube : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = true ->
  rcof L (fun m => ceval t E (dup d) m (dscons (dsubst d r') dvar)).
Proof.
  intros Hr Ha; unfold L, ceval; split; intros [| n].
  - exists 0; exact I.
  - exists (S n); rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
  - exists 0; exact I.
  - exists (S (S n)); rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono (S n) (S n) ltac:(lia))); [| apply seq_refl].
    exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho (S n) (S (S n)) G ltac:(lia)))).
Qed.

(** The code line, and the environment of the composition at the
    abstraction of its decoding, whose slots the parts [P] value. *)
Let cl := ceval c E (dup d).
Let Ecl (P : list tm) :=
  abs_env (comp_shift sigma (ceval b rho delta)) (cvtube (ceval t E (dup d))) P (ccode_env cl dvar).

(** Readings of the code line: at a fuel and an environment's fuel at
    most [m'], below its reading at [m'], and above it at more. *)
Lemma cl_le n m m' : n <= m' -> m <= m' ->
  rle (eval n c (venv dshift (venv sigma (cat rho m))) (dup d) dvar) (cl m' dvar).
Proof.
  intros H H'; apply (proj1 (fuel_mono n m' H)); [| apply seq_refl].
  exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho m m' G H'))).
Qed.

Lemma cl_le' n m m' : n <= m -> m <= m' ->
  rle (cl n dvar) (eval m c (venv dshift (venv sigma (cat rho m'))) (dup d) dvar).
Proof.
  intros H H'; apply (proj1 (fuel_mono n m H)); [| apply seq_refl].
  exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho n m' G ltac:(lia)))).
Qed.

(** Off the cofibration and along a direction not trivial there, where
    the code line reads a code at the identity stage, the composition
    reads, up to the fuel, the composition at the abstraction of the
    code's decoding: its slots are the paths [cvtube] of the
    decoding's term parts under the code's environment, the tube is the
    composition's tube as a path, and the base is the composition's
    base (Evaluation.v's [vcom_el]). *)
Lemma rcof_com_el_code A1 delta1 : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> ccode cl dvar A1 delta1 ->
  rcof L (fun m => ceval (com (ty_abs [] 2 (ty_dsubst delta1 A1))
    (dsubst d r) (dsubst d r') (csubst d a) (papp (var 1) (dvar 0)) (var 0))
    (Ecl (ty_parts [] (ty_dsubst delta1 A1))) dvar m dvar).
Proof.
  intros Hr Ha (m0 & rhoc & Hc); unfold L; split.
  - intros [| [| n]]; [exists 0; exact I | exists 0; unfold ceval; rewrite eval_com_el; cbv zeta;
      fold d; rewrite Hr, Ha; exact I |].
    exists (S (S n) + m0); unfold ceval at 1; rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    assert (HM : rle (RCode A1 rhoc delta1) (cl (S (S n) + m0) dvar)).
    { rewrite <- Hc; apply (proj1 (fuel_mono m0 (S (S n) + m0) ltac:(lia)));
        [apply cat_le; [apply cereg_shift, cereg_shift, G | lia] | apply seq_refl]. }
    destruct (rle_code_r _ _ _ _ HM) as (rhoM & deM & EM & HdM & HeM).
    pose proof (cl_le (S n) (S (S n)) (S (S n) + m0) ltac:(lia) ltac:(lia)) as HX; rewrite EM in HX.
    destruct (rle_code_l _ _ _ _ HX) as [EX | (rhoX & deX & EX & HdX & HeX)]; rewrite EX; [exact I |].
    cbn [vcom_el]; rewrite (ty_dsubst_ext A1 deX delta1) by (intros i; rewrite HdX, HdM; reflexivity).
    unfold ceval; apply (proj1 (fuel_mono n (S (S n) + m0) ltac:(lia))); [| apply seq_refl].
    intros [| [| k]]; cbn [econs cat Ecl abs_env ccons].
    + unfold comp_shift; apply vle_shift; unfold ceval.
      apply (proj1 (fuel_mono (S n) (S (S n) + m0) ltac:(lia)));
        [apply cat_le; [exact G | lia] | apply seq_refl].
    + apply vle_vtube; unfold ceval; apply (proj1 (fuel_mono (S n) (S (S n) + m0) ltac:(lia)));
        [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _
        (cat_le rho (S (S n)) (S (S n) + m0) G ltac:(lia)))).
    + apply vle_vtube; unfold ceval; apply (proj1 (fuel_mono n (S (S n) + m0) ltac:(lia)));
        [| apply seq_refl].
      intros i; unfold cat, ccode_env; rewrite EM; exact (HeX i).
  - intros [| m]; [exists 0; exact I |].
    exists (S (S (S m + m0))); unfold ceval at 2; rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    assert (HX : rle (RCode A1 rhoc delta1)
      (eval (S (S m + m0)) c (venv dshift (venv sigma (cat rho (S (S (S m + m0)))))) (dup d) dvar)).
    { rewrite <- Hc; exact (cl_le' m0 (S (S m + m0)) (S (S (S m + m0))) ltac:(lia) ltac:(lia)). }
    destruct (rle_code_r _ _ _ _ HX) as (rhoX & deX & EX & HdX & HeX); rewrite EX.
    cbn [vcom_el]; rewrite (ty_dsubst_ext A1 deX delta1) by (intros i; rewrite HdX; reflexivity).
    unfold ceval; apply (proj1 (fuel_mono (S m) (S m + m0) ltac:(lia))); [| apply seq_refl].
    intros [| [| k]]; cbn [econs cat Ecl abs_env ccons].
    + unfold comp_shift; apply vle_shift; unfold ceval.
      apply (proj1 (fuel_mono (S m) (S (S m + m0)) ltac:(lia)));
        [apply cat_le; [exact G | lia] | apply seq_refl].
    + apply vle_vtube; unfold ceval; apply (proj1 (fuel_mono (S m) (S (S m + m0)) ltac:(lia)));
        [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _
        (cat_le rho (S m) (S (S (S m + m0))) G ltac:(lia)))).
    + apply vle_vtube; unfold ceval; apply (proj1 (fuel_mono (S m) (S m + m0) ltac:(lia)));
        [| apply seq_refl].
      intros i; unfold cat, ccode_env.
      pose proof (cl_le' (S m) (S (S m + m0)) (S (S (S m + m0))) ltac:(lia) ltac:(lia)) as HY.
      rewrite EX in HY.
      destruct (rle_code_l _ _ _ _ HY) as [EY | (rhoY & deY & EY & _ & HeY)]; rewrite EY;
        [apply vle_vbot | exact (HeY i)].
Qed.

(** Off the cofibration and along a direction not trivial there, where
    the code line reads a neutral code at the identity stage, the
    composition reads, up to the fuel, [vcom_el] at that neutral: the
    neutral composition of the readbacks of its tube at the faces and
    of its base, reflected at the decoding at the target. *)
Lemma rcof_com_el_ne e : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> ccne cl dvar e ->
  rcof L (fun m => vcom_el m (RNf e) c (venv sigma (cat rho m)) d (dsubst d r) (dsubst d r')
    (csubst d a) (ceval t E (dup d) m) (comp_shift sigma (ceval b rho delta) m)).
Proof.
  intros Hr Ha (m0 & Hc); unfold L; split.
  - intros [| n]; [exists 0; exact I |].
    exists (S n + m0); unfold ceval at 1; rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    assert (HM : cl (S n + m0) dvar = RNf e).
    { apply rnf_le_inv; rewrite <- Hc; apply (proj1 (fuel_mono m0 (S n + m0) ltac:(lia)));
        [apply cat_le; [apply cereg_shift, cereg_shift, G | lia] | apply seq_refl]. }
    apply (proj1 (proj2 (fuel_mono n (S n + m0) ltac:(lia)))).
    + rewrite <- HM; exact (cl_le n (S n) (S n + m0) ltac:(lia) ltac:(lia)).
    + exact (env_le_venv sigma _ _ (cat_le rho (S n) (S n + m0) G ltac:(lia))).
    + apply seq_refl.
    + apply (proj1 (fuel_mono n (S n + m0) ltac:(lia))); [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho (S n) (S n + m0) G ltac:(lia)))).
    + unfold comp_shift; apply vle_shift; unfold ceval.
      apply (proj1 (fuel_mono n (S n + m0) ltac:(lia))); [apply cat_le; [exact G | lia] | apply seq_refl].
  - intros m; exists (S (m + m0)); unfold ceval at 3; rewrite eval_com_el; cbv zeta; fold d; rewrite Hr, Ha.
    assert (HX : eval (m + m0) c (venv dshift (venv sigma (cat rho (S (m + m0))))) (dup d) dvar = RNf e).
    { apply rnf_le_inv; rewrite <- Hc; exact (cl_le' m0 (m + m0) (S (m + m0)) ltac:(lia) ltac:(lia)). }
    rewrite HX; apply (proj1 (proj2 (fuel_mono m (m + m0) ltac:(lia)))).
    + cbn; reflexivity.
    + exact (env_le_venv sigma _ _ (cat_le rho m (S (m + m0)) G ltac:(lia))).
    + apply seq_refl.
    + apply (proj1 (fuel_mono m (m + m0) ltac:(lia))); [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho m (S (m + m0)) G ltac:(lia)))).
    + unfold comp_shift; apply vle_shift; unfold ceval.
      apply (proj1 (fuel_mono m (m + m0) ltac:(lia))); [apply cat_le; [exact G | lia] | apply seq_refl].
Qed.

End El.
