(** Monotonicity of C2's evaluation, [unglue], application, [if] and
    readback in the fuel and in the environment, with stages equal pointwise, and its
    corollary: a normal form found with some fuel is found with every
    larger fuel, so any two fuels that suffice give the same normal form;
    and the search of the fuels for one that suffices.
    Its components at evaluation and readback are stated once, for
    later files ([eval_le], [readback_le], [readback_ty_le]).

    Source: Written here, following C1c's Fuel.v (CartesianPiSigma),
    with the cases of Glue types, after Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §3.2 (p. 21): there evaluation is partial and defined by
    its graph, so a result is unique by determinism of the graph; here
    the fuel of Evaluation.v stands for the graph, and uniqueness is
    monotonicity. The proof is by induction on the smaller fuel, for all
    the functions at once. The search is Stdlib's [ConstructiveEpsilon].

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.FuelOrder, CartesianGlue.Evaluation,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia ConstructiveEpsilon.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianGlue Require Export FuelOrder Evaluation.

(** * Monotonicity *)

(** A system found from some readings is found from readings that
    find at least as much. *)
Lemma rbsys_mono (rb rb' : eqn -> option tm) es s :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys rb es = Some s -> rbsys rb' es = Some s.
Proof.
  intros H; revert s; induction es as [| e es IH]; intros s E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

Lemma rbsys_ty_mono (rb rb' : eqn -> option ty) es S' :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys_ty rb es = Some S' ->
  rbsys_ty rb' es = Some S'.
Proof.
  intros H; revert S'; induction es as [| e es IH]; intros S' E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys_ty rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

(** Closes an [rle] goal between equal readings. *)
Ltac rle_ok := first [reflexivity | apply rle_refl | exact I].

Theorem fuel_mono n : forall m, n <= m ->
  (forall t rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
     vle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall a rho rho' delta delta' wf wf' g g', env_le rho rho' -> seq delta delta' ->
     vle wf wf' -> vle g g' ->
     vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g')) /\
  (forall f f' a a', rle f f' -> vle a a' -> rle (vapp n f a) (vapp m f' a')) /\
  (forall p p' r, rle p p' -> rle (vpapp n p r) (vpapp m p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', env_le rho rho' ->
     seq delta delta' -> vle b b' -> vle w1 w1' -> vle w2 w2' ->
     rle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2')) /\
  (forall A rho rho' delta delta' v v' x, env_le rho rho' -> seq delta delta' ->
     vle v v' ->
     readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x) /\
  (forall A rho rho' delta delta' X, env_le rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X).
Proof.
  induction n as [| n IH]; intros m Hm.
  { repeat split; intros; simpl in *; try discriminate; try exact I; intros s; exact I. }

  destruct m as [| m]; [lia |].
  destruct (IH m ltac:(lia)) as (Hev & Hun & Hap & Hpa & Hif & Hrb & Hrt).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f g];
    simpl; intros sigma; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd.
    + apply Hr.
    + rle_ok.
    + rle_ok.
    + apply Hif; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + simpl; repeat split; [exact Hsd | apply env_le_venv, Hr].
    + apply Hap; [apply Hev; assumption | apply vle_shift, Hev; assumption].
    + split; apply Hev; assumption.
    + apply rle_fst, Hev; assumption.
    + apply rle_snd; [apply Hev; assumption |].
      apply vle_shift; intros s; apply rle_fst, Hev; assumption.
    + intros r; apply Hev; [apply env_le_venv, Hr | apply dscons_seq, Hsd].
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, Hev; assumption.
    + destruct A as [| | | | c T f B];
        [| apply Hev; assumption ..
         | rewrite (csubst_ext _ _ c (dup_ext _ _ Hsd)); destruct (decide _ _); apply Hev; assumption].
      rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
      assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      destruct (dim_eqb _ _); [apply Hev; assumption |].
      destruct (decide _ _); [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
      apply rle_stuck; [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
      apply Hev; assumption.
    + rle_ok.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; [assumption | assumption | apply Hev; assumption | apply Hev; assumption].
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply rle_unglue, Hg].
    apply Hap; [apply rle_fst, Hwf | apply vle_shift, Hg].
  - intros f f' a a' Hf Ha; destruct f; simpl in Hf |- *.
    + subst; rle_ok.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & <- & Hf).
      destruct t; try rle_ok.
      destruct (readback n t1 r s a) eqn:E; [| exact I].
      rewrite (Hrb _ _ _ _ _ _ _ _ Hf Hd Ha E).
      apply rle_reflect; [apply env_le_econs |]; assumption.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & Hf).
      apply Hev; [apply env_le_econs |]; assumption.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + exact I.
  - intros p p' r Hp; destruct p; simpl in Hp |- *.
    + subst; rle_ok.
    + destruct p'; try contradiction; destruct Hp as (<- & Hd & <- & Hp).
      destruct t; try rle_ok.
      destruct r; [apply Hev; assumption | apply Hev; assumption |].
      apply rle_reflect; [exact Hp | apply dscons_seq; exact Hd].
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; apply Hp.
    + destruct p'; try contradiction; rle_ok.
    + exact I.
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
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | | | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + exact I.
  - intros A rho rho' delta delta' v v' x Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl in E |- *.
    + exact (rnfo_le _ _ _ (Hv dvar) E).
    + destruct (readback n B _ delta _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E1); [| | reflexivity].
      * apply env_le_econs; [apply vle_reflect; [apply env_le_renv, Hr | exact Hd] |].
        apply env_le_renv, Hr.
      * intros sigma; apply Hap; [apply rle_ren, Hv |].
        apply vle_shift, vle_reflect; [apply env_le_renv, Hr | exact Hd].
    + destruct (readback n A rho delta _) eqn:E1; [| discriminate].
      destruct (readback n B _ delta _) eqn:E2; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd _ E1); [intros sigma; apply rle_fst, Hv |].
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E2); [| | reflexivity].
      * apply env_le_econs; [intros sigma; apply rle_fst, Hv | exact Hr].
      * intros sigma; apply rle_snd; [apply Hv |].
        apply vle_shift; intros s; apply rle_fst, Hv.
    + destruct (readback n A _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ _ _ E1); [apply env_le_venv, Hr | | | reflexivity].
      * intros [| i]; [reflexivity | apply dcomp_seq; [apply seq_refl | exact Hd]].
      * intros sigma; apply Hpa, Hv.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _); [exact (Hrb _ _ _ _ _ _ _ _ Hr Hd Hv E) |].
      destruct (rbsys _ _) eqn:E0; [| discriminate].
      destruct (readback n B _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) Hv) E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (env_le_venv _ _ _ Hr)
        (dcomp_seq _ _ _ _ (seq_refl _) Hd) (vle_shift _ _ _ Hv)) E0).
      reflexivity.
  - intros A rho rho' delta delta' X Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl in E |- *.
    + exact E.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply vle_reflect; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply vle_reflect; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrt _ _ _ _ _ _ (env_le_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _); [exact (Hrt _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys_ty _ _) eqn:E0; [| discriminate].
      destruct (rbsys _ _) eqn:E2; [| discriminate].
      destruct (readback_ty n B _ _) eqn:E1; [| discriminate].
      pose proof (fun e => env_le_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      rewrite (rbsys_ty_mono _ _ _ _ (fun e x => Hrt _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (Hr' e) (Hd' e)
        (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
Qed.


(** * Components

    The components of [fuel_mono] that later files use, stated once,
    so that a conjunct added to it changes this file only. *)

Corollary eval_le n m t rho rho' delta sigma : n <= m -> env_le rho rho' ->
  rle (eval n t rho delta sigma) (eval m t rho' delta sigma).
Proof. intros Hl Hr; apply (proj1 (fuel_mono n m Hl)); [exact Hr | apply seq_refl]. Qed.

Corollary readback_le n m A rho rho' delta delta' v v' x :
  n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
Proof. intros Hl; apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl))))))). Qed.

Corollary readback_ty_le n m A rho rho' delta delta' X :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X.
Proof. intros Hl; apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl))))))). Qed.

(** * The normalization function *)

Corollary norm_mono n m Gamma A t x :
  n <= m -> norm n Gamma A t = Some x -> norm m Gamma A t = Some x.
Proof.
  intros Hm; destruct (fuel_mono n m Hm) as (Hev & _ & _ & _ & _ & Hrb & _).
  apply Hrb; [apply env_le_refl | apply seq_refl | apply Hev; [apply env_le_refl | apply seq_refl]].
Qed.

Corollary normty_mono n m Gamma A X :
  n <= m -> normty n Gamma A = Some X -> normty m Gamma A = Some X.
Proof.
  intros Hm; destruct (fuel_mono n m Hm) as (_ & _ & _ & _ & _ & _ & Hrt).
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

(** * Search *)

(** A value found at some fuel is found by searching the fuels in
    order (Stdlib's [ConstructiveEpsilon]). *)
Definition fuel_search {X} (f : nat -> option X) :
  (exists n v, f n = Some v) -> {v | exists n, f n = Some v}.
Proof.
  intros Ex.
  assert (Hd : forall n, {f n <> None} + {~ f n <> None}).
  { intros n; destruct (f n); [left; discriminate | right; tauto]. }
  destruct (constructive_indefinite_ground_description_nat _ Hd) as [n Hn].
  { destruct Ex as (n & v & E); exists n; rewrite E; discriminate. }
  destruct (f n) as [v |] eqn:E; [exact (exist _ v (ex_intro _ n E)) |].
  exfalso; exact (Hn eq_refl).
Defined. (* computes: a search, run by reduction *)
