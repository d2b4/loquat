(** The fuel of C4-SNe's readback suffices: readback with any fuel at
    least [fuel T v] gives what [fuel T v] gives, for values that
    evaluation produces. [rdepth] reads the line of a path type at
    [dscons (dvar 0) dvar], which identifies the line's dimension with
    the first one of the context, while readback reads it at a fresh
    variable; the two readings have the same depth, since one renames
    the dimension variables of the other.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments"). The
    renaming of readings it uses, [rren], is in RenameReadings.v.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.RenameReadings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export RenameReadings.

(** * The parts that readback reads *)

Lemma tline_ren T : tren dvar T T -> tren dvar (tline T) (tline T).
Proof.
  intros H s s' c' Hc' Hs; unfold tline.
  assert (E : s' 0 = dsubst c' (s 0)) by apply Hs.
  rewrite E; apply rline_ren, H; [exact Hc' |].
  intros n; apply Hs.
Qed.

Lemma vline_ren v : vren dvar v v -> vren dvar (vline v) (vline v).
Proof.
  intros H s s' c' Hc' Hs; unfold vline.
  assert (E : s' 0 = dsubst c' (s 0)) by apply Hs.
  rewrite E; apply rapp_ren, H; [exact Hc' |].
  intros n; apply Hs.
Qed.

Lemma tend_ren r T : r = d0 \/ r = d1 -> tren dvar T T -> tren dvar (tend r T) (tend r T).
Proof.
  intros Hr H s s' c' Hc' Hs; unfold tend.
  replace r with (dsubst c' r) at 2 by (destruct Hr; subst; reflexivity).
  apply rline_ren, H; auto.
Qed.

Lemma vend0_ren T : tren dvar T T -> vren dvar (vend0 T) (vend0 T).
Proof. intros H s s' c' Hc' Hs; apply rend0_ren, H; auto. Qed.

Lemma vend1_ren T : tren dvar T T -> vren dvar (vend1 T) (vend1 T).
Proof. intros H s s' c' Hc' Hs; apply rend1_ren, H; auto. Qed.

Lemma vdecode_ren v : vren dvar v v -> tren dvar (vdecode v) (vdecode v).
Proof. intros H s s' c' Hc' Hs; apply decode_ren, H; auto. Qed.

(** * Depth at a fresh variable *)

(** The contraction of the first two dimensions, at which [rdepth]
    reads a line. *)
Definition contr : stage := dscons (dvar 0) dvar.

Lemma dren_contr : dren contr.
Proof. intros [| n]; [now exists 0 | now exists n]. Qed.

Lemma dren_id : dren dvar.
Proof. intros n; now exists n. Qed.

Lemma tren_seq T s s' : tren dvar T T -> seq s s' -> rtren dvar (T s) (T s').
Proof.
  intros H Hs; apply H; [apply dren_id |].
  intros n; unfold dcomp; simpl; rewrite dsubst_id; symmetry; apply Hs.
Qed.

Lemma vren_seq v s s' : vren dvar v v -> seq s s' -> rren dvar (v s) (v s').
Proof.
  intros H Hs; apply H; [apply dren_id |].
  intros n; unfold dcomp; simpl; rewrite dsubst_id; symmetry; apply Hs.
Qed.

Lemma rdepth_tline T : tren dvar T T -> rdepth (tline T dvar) = rdepth (rline (T dvar) (dvar 0)).
Proof.
  intros H.
  rewrite (rdepth_ren contr _ _ eq_refl (tline_ren T H dvar contr contr dren_contr
    (seq_refl _))).
  unfold tline; apply (rdepth_ren dvar _ _ eq_refl), (rline_ren dvar _ _ (dvar 0)).
  apply tren_seq; [exact H | intros [| n]; reflexivity].
Qed.

Lemma vdepth_vline v : vren dvar v v -> vdepth (vline v dvar) = vdepth (rapp (v dvar) (dvar 0)).
Proof.
  intros H.
  rewrite (vdepth_ren contr _ _ eq_refl (vline_ren v H dvar contr contr dren_contr
    (seq_refl _))).
  unfold vline; apply (vdepth_ren dvar _ _ eq_refl), (rapp_ren dvar _ _ (dvar 0)).
  apply vren_seq; [exact H | intros [| n]; reflexivity].
Qed.

Lemma vdepth_rapp a : vdepth (rapp a (dvar 0)) <= vdepth a.
Proof. destruct a; simpl; lia. Qed.

Lemma rdepth_decode a : rdepth (decode a) <= vdepth a.
Proof. destruct a; simpl; lia. Qed.

(** * Readback is stable in its fuel *)

Lemma readback_fuel_all n :
  (forall m T v, tren dvar T T -> vren dvar v v -> fuel T v <= n -> fuel T v <= m ->
     readback n T v = readback m T v) /\
  (forall m T, tren dvar T T -> tfuel T <= n -> tfuel T <= m ->
     readback_code n T = readback_code m T).
Proof.
  induction n as [| n IH]; [unfold fuel, tfuel; split; intros; lia |].
  split; [intros [| m] T v HT Hv Hn Hm | intros [| m] T HT Hn Hm];
    unfold fuel, tfuel in *; try lia; simpl.
  - destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
    + f_equal; apply IH; auto using tline_ren, vline_ren;
        rewrite rdepth_tline, vdepth_vline, E by auto; simpl in *;
        pose proof (vdepth_rapp (v dvar)); lia.
    + apply IH; auto using vdecode_ren; unfold vdecode; simpl in *;
        pose proof (rdepth_decode (v dvar)); lia.
  - destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
    assert (HL : S (rdepth (tline T dvar)) <= rdepth (RTPath L e0 e1)) by
      (rewrite rdepth_tline, E by auto; simpl; lia).
    assert (H0 : S (rdepth (tend d0 T dvar) + vdepth (vend0 T dvar))
                 <= rdepth (RTPath L e0 e1)) by
      (unfold tend, vend0; rewrite E; simpl; lia).
    assert (H1 : S (rdepth (tend d1 T dvar) + vdepth (vend1 T dvar))
                 <= rdepth (RTPath L e0 e1)) by
      (unfold tend, vend1; rewrite E; simpl; lia).
    f_equal; apply IH; auto using tline_ren, tend_ren, vend0_ren, vend1_ren; lia.
Qed.

Lemma readback_fuel n T v :
  tren dvar T T -> vren dvar v v -> fuel T v <= n ->
  readback n T v = readback (fuel T v) T v.
Proof. intros; apply (readback_fuel_all n); auto. Qed.

Lemma readback_code_fuel n T :
  tren dvar T T -> tfuel T <= n -> readback_code n T = readback_code (tfuel T) T.
Proof. intros; apply (readback_fuel_all n); auto. Qed.

Lemma readback_ty_fuel_le n m T :
  tren dvar T T -> tfuel T <= n -> tfuel T <= m -> readback_ty n T = readback_ty m T.
Proof.
  revert m T; induction n as [| n IH]; intros [| m] T HT Hn Hm; unfold tfuel in *;
    try lia; simpl.
  destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
  f_equal; [apply IH | apply (readback_fuel_all n) .. ];
    auto using tline_ren, tend_ren, vend0_ren, vend1_ren;
    unfold tfuel, fuel, tend, vend0, vend1; try rewrite rdepth_tline by auto;
    rewrite E; simpl in *; lia.
Qed.

Lemma readback_ty_fuel n T :
  tren dvar T T -> tfuel T <= n -> readback_ty n T = readback_ty (tfuel T) T.
Proof. intros; apply readback_ty_fuel_le; auto. Qed.

(** * The normalization function *)

Lemma norm_fuel Gamma A t n :
  let T := evalty A (env Gamma (fun n => n)) dvar in
  let v := eval t (env Gamma (fun n => n)) dvar in
  fuel T v <= n -> readback n T v = norm Gamma A t.
Proof.
  intros T v H; apply readback_fuel; [apply evalty_rren, env_rren | apply eval_rren, env_rren
    | exact H].
Qed.

Lemma normty_fuel Gamma A n :
  let T := evalty A (env Gamma (fun n => n)) dvar in
  tfuel T <= n -> readback_ty n T = normty Gamma A.
Proof. intros T H; apply readback_ty_fuel; [apply evalty_rren, env_rren | exact H]. Qed.
