(** Monotonicity of C2-Plain's evaluation and readback in the fuel and
    in the order of FuelOrder.v: more fuel, or readings with more of
    their [RBot]s defined, give readings at least as defined, and
    readbacks found stay the same; so two fuels that suffice give the
    same normal form.

    Source: Written here, following C2's Fuel.v (CartesianGlue) for the
    fragment, with the cases of readback's systems of types and of the
    open terms of an equivalence, after Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.2 (p. 21).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.FuelOrder, CartesianInterval.Faces,
    CartesianGlue_Plain.Evaluation, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianGlue_Plain Require Export FuelOrder Evaluation.

(** * Systems *)

(** A system found from some readings is found from readings that
    find at least as much. *)
Lemma rbsys_mono (rb rb' : eqn -> option tm) es s :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys rb es = Some s -> rbsys rb' es = Some s.
Proof.
  intros H; revert s; induction es as [| e es IH]; intros s E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

Lemma rbsys_ty_mono (rb rb' : eqn -> option ty) es s :
  (forall e x, rb e = Some x -> rb' e = Some x) ->
  rbsys_ty rb es = Some s -> rbsys_ty rb' es = Some s.
Proof.
  intros H; revert s; induction es as [| e es IH]; intros s E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys_ty rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

(** Closes an [rle] goal between equal readings. *)
Ltac rle_ok := first [reflexivity | apply rle_refl | exact I].

(** * Monotonicity *)

Theorem fuel_mono n : forall m, n <= m ->
  (forall t rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
     vle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall a e rho rho' delta delta' g g', env_le rho rho' -> seq delta delta' ->
     vle g g' -> vle (vunglue_at n a e rho delta g) (vunglue_at m a e rho' delta' g')) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', env_le rho rho' ->
     seq delta delta' -> vle b b' -> vle w1 w1' -> vle w2 w2' ->
     rle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2')) /\
  (forall A rho rho' delta delta' v v' x, env_le rho rho' -> seq delta delta' ->
     vle v v' ->
     readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x) /\
  (forall A B f rho rho' delta delta' x, env_le rho rho' -> seq delta delta' ->
     readback_open n A B f rho delta = Some x -> readback_open m A B f rho' delta' = Some x) /\
  (forall A rho rho' delta delta' X, env_le rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X).
Proof.
  induction n as [| n IH]; intros m Hm.
  { repeat split; intros; simpl in *; try discriminate; try exact I; intros s; exact I. }
  destruct m as [| m]; [lia |].
  destruct (IH m ltac:(lia)) as (Hev & Hun & Hif & Hrb & Hro & Hrt).
  split; [| split; [| split; [| split; [| split]]]].
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f g];
    simpl; intros sigma; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd;
    try rle_ok.
    + apply Hr.
    + apply Hif; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; [assumption | assumption | apply Hev; assumption].
  - intros a e rho rho' delta delta' g g' Hr Hd Hg sigma; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply rle_unglue, Hg].
    destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try rle_ok.
    destruct t1; try rle_ok.
    apply Hev; [apply env_le_econs; [apply vle_shift, Hg | apply env_le_venv, Hr] |].
    apply dcomp_seq; [apply seq_refl | exact Hd].
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      rle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                 readback n C (econs vtrue rho) delta w1,
                 readback n C (econs vfalse rho) delta w2 with
           | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' e v1 v2)
           | _, _, _ => RBot end)
          (match readback_ty m C (econs vvar0 (renv S rho')) delta',
                 readback m C (econs vtrue rho') delta' w1',
                 readback m C (econs vfalse rho') delta' w2' with
           | Some C', Some v1, Some v2 => rreflect C (econs b' rho') delta' (tif C' e v1 v2)
           | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n C _ delta) eqn:E1; [| exact I].
      destruct (readback n C (econs vtrue rho) delta w1) eqn:E2; [| exact I].
      destruct (readback n C (econs vfalse rho) delta w2) eqn:E3; [| exact I].
      rewrite (Hrt _ _ _ _ _ _
        (env_le_econs _ _ _ _ (vle_refl _) (env_le_renv _ _ _ Hr)) Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_le_econs _ _ _ _ (vle_refl _) Hr) Hd Hw1 E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_le_econs _ _ _ _ (vle_refl _) Hr) Hd Hw2 E3).
      apply rle_reflect; [apply env_le_econs |]; assumption. }
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + exact I.
  - intros A rho rho' delta delta' v v' x Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl in E |- *; try discriminate.
    + exact (rnfo_le _ _ _ (Hv dvar) E).
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrb _ _ _ _ _ _ _ _ Hr Hd Hv E) |].
      destruct (rbsys _ _) eqn:E0; [| discriminate].
      destruct (readback n B _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hun _ _ _ _ _ _ _ _ Hr Hd Hv) E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (env_le_venv _ _ _ Hr)
        (dcomp_seq _ _ _ _ (seq_refl _) Hd) (vle_shift _ _ _ Hv)) E0).
      reflexivity.
  - intros A B f rho rho' delta delta' x Hr Hd E; simpl in E |- *.
    assert (Hx : env_le (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                   (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
      by (apply env_le_econs; [apply vle_reflect; [apply env_le_renv, Hr | exact Hd]
                              | apply env_le_renv, Hr]).
    exact (Hrb _ _ _ _ _ _ _ _ Hx Hd (Hev _ _ _ _ _ Hx Hd) E).
  - intros A rho rho' delta delta' X Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl in E |- *; try discriminate.
    + exact E.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrt _ _ _ _ _ _ Hr Hd E) |].
      destruct f as [| | | | | | f1 f2 | | | | | | | | |]; try discriminate.
      destruct f1; try discriminate; destruct f2; try discriminate.
      assert (Hf : forall p, env_le (venv (face_mgu p) rho) (venv (face_mgu p) rho') /\
                     seq (dcomp (face_mgu p) delta) (dcomp (face_mgu p) delta'))
        by (intros p; split; [apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]).
      destruct (rbsys_ty _ _) eqn:E1; [| discriminate].
      destruct (rbsys (fun p => readback_open n T B _ _ _) _) eqn:E2; [| discriminate].
      destruct (rbsys (fun p => readback_open n B T _ _ _) _) eqn:E3; [| discriminate].
      destruct (readback_ty n B _ _) eqn:E4; [| discriminate].
      rewrite (rbsys_ty_mono _ _ _ _
        (fun p x => Hrt _ _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p))) E1).
      rewrite (rbsys_mono _ _ _ _
        (fun p x => Hro _ _ _ _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p))) E2).
      rewrite (rbsys_mono _ _ _ _
        (fun p x => Hro _ _ _ _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p))) E3).
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E4); exact E.
Qed.

(** * Components *)

Corollary eval_le n m t rho rho' delta sigma : n <= m -> env_le rho rho' ->
  rle (eval n t rho delta sigma) (eval m t rho' delta sigma).
Proof. intros Hl Hr; apply (proj1 (fuel_mono n m Hl)); [exact Hr | apply seq_refl]. Qed.

Corollary readback_le n m A rho rho' delta delta' v v' x :
  n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
Proof. intros Hl; apply (proj1 (proj2 (proj2 (proj2 (fuel_mono n m Hl))))). Qed.

Corollary readback_ty_le n m A rho rho' delta delta' X :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X.
Proof. intros Hl; apply (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl)))))). Qed.

(** * The normalization function *)

Corollary norm_mono n m Gamma A t x :
  n <= m -> norm n Gamma A t = Some x -> norm m Gamma A t = Some x.
Proof.
  intros Hm; destruct (fuel_mono n m Hm) as (Hev & _ & _ & Hrb & _).
  apply Hrb; [apply env_le_refl | apply seq_refl | apply Hev; [apply env_le_refl | apply seq_refl]].
Qed.

Corollary normty_mono n m Gamma A X :
  n <= m -> normty n Gamma A = Some X -> normty m Gamma A = Some X.
Proof.
  intros Hm; destruct (fuel_mono n m Hm) as (_ & _ & _ & _ & _ & Hrt).
  apply Hrt; [apply env_le_refl | apply seq_refl].
Qed.

(** Two fuels that suffice give the same normal form. *)
Corollary norm_fuel_irrel n m Gamma A t x y :
  norm n Gamma A t = Some x -> norm m Gamma A t = Some y -> x = y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (norm_mono _ _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (norm_mono _ _ _ _ _ _ H Ey) in Ex; congruence.
Qed.

Corollary normty_fuel_irrel n m Gamma A X Y :
  normty n Gamma A = Some X -> normty m Gamma A = Some Y -> X = Y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (normty_mono _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (normty_mono _ _ _ _ _ H Ey) in Ex; congruence.
Qed.
