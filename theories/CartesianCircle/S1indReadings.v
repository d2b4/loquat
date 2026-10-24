(** The readings of C3's [s1ind] at a normal form of the circle: at
    [base], what the branch at [base] reads; at [loop] at a dimension
    variable, the branch at [loop] applied there; at any other normal
    form, the reflection of the neutral
    [s1ind] of the readbacks of its motive, under a fresh variable, and
    of its branches, under [base] and under [loop] at a fresh
    dimension; and at a stuck composition, the evaluation of
    [s1ind_com] under its base, its tube read as a path and the
    branches.

    Source: Written here, after C3's IfReadings.v, whose readings of
    [if] at a normal form of [bool] it restates at the circle, with
    C3's Evaluation.v ([vs1ind]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Evaluation, CartesianCircle.Typing.

    License: MIT. *)

From Loquat.CartesianCircle Require Import Typing.
From Loquat.CartesianCircle Require Export Evaluation.

Lemma vs1ind_base n C rho delta wb wl x :
  x dvar = RNf tbase -> vs1ind (S n) C rho delta wb wl x = wb dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** The right side of [E_s1ind_com] that [vs1ind] evaluates at a
    stuck composition: the motive [C] under the base, the tube, and the
    branches at [base] and [loop], variables [0] to [3]. *)
Definition s1ind_comt (C : ty) (r r' : dim) (a : cof) : tm :=
  s1ind_com (ty_ren (up_ren (fun k => 4 + k)) C) (var 2) (papp (var 3) (dvar 0)) r r' a
    (papp (var 1) (dvar 0)) (var 0).

Lemma vs1ind_hcom n C rho delta wb wl x r r' a t u :
  x dvar = RHcom r r' a t u -> vs1ind (S n) C rho delta wb wl x =
  eval n (s1ind_comt (ty_dsubst delta C) r r' a) (econs u (econs (vtube t) (econs wb (econs wl rho))))
    dvar dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vs1ind_loop n C rho delta wb wl x j :
  x dvar = RNf (tloop (dvar j)) -> vs1ind (S n) C rho delta wb wl x = vpapp n (wl dvar) (dvar j).
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** A normal form that selects a branch: [base], or [loop] at a
    dimension variable. *)
Definition s1sel (e : tm) : Prop := e = tbase \/ exists j, e = tloop (dvar j).

Lemma vs1ind_ne n C rho delta wb wl x e TC tb tl : ~ s1sel e ->
  x dvar = RNf e ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  readback n C (econs vbase rho) delta wb = Some tb ->
  readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
    (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) = Some tl ->
  vs1ind (S n) C rho delta wb wl x = rreflect C (econs x rho) delta (s1ind TC tb tl e).
Proof.
  intros He E E1 E2 E3; simpl; rewrite E, E1, E2, E3.
  destruct e; try reflexivity; try (exfalso; apply He; left; reflexivity).
  destruct d; try reflexivity; exfalso; apply He; right; eexists; reflexivity.
Qed.
