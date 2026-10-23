(** The readings of C3's [s1ind] at a normal form of the circle: at
    [base], what the branch at [base] reads; at [loop] at a dimension
    variable, the branch at [loop] applied there; at any other normal
    form, the reflection of the neutral
    [s1ind] of the readbacks of its motive, under a fresh variable, and
    of its branches, under [base] and under [loop] at a fresh
    dimension.

    Source: Written here, after C3's IfReadings.v, whose readings of
    [if] at a normal form of [bool] it restates at the circle, with
    C3's Evaluation.v ([vs1ind]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Evaluation.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Evaluation.

Lemma vs1ind_base n C rho delta wb wl x :
  x dvar = RNf tbase -> vs1ind (S n) C rho delta wb wl x = wb dvar.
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
