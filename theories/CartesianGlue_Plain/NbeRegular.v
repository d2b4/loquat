(** Pointwise equality and regularity of C2-Plain's computations:
    [comp_eq], the pointwise equality [req] of ReadingLaws.v at each
    fuel and stage, for computations and their environments, and
    regularity ([creg] of NbePer.v) of environments and of computations
    related by [cper]; both preserved by shifting by a stage, renaming,
    [unglue], evaluation and the open terms of an equivalence; shifting
    twice is shifting by the composite, for a regular computation.

    Source: Written here, following C2's NbeRegular.v (CartesianGlue)
    for the fragment. Departure: C2-Plain's [unglue] reads its
    environment, to evaluate the function of its equivalence, so its
    laws ask the environment equal or regular too.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePer, CartesianGlue_Plain.EvalStage,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianGlue_Plain Require Import EvalStage.
From Loquat.CartesianGlue_Plain Require Export NbePer.

(** * Pointwise equality *)

Definition comp_eq (c d : comp) : Prop := forall m sigma, req (c m sigma) (d m sigma).
Definition ceenv (rho rho' : cenv) : Prop := forall k, comp_eq (rho k) (rho' k).

Lemma comp_eq_refl c : comp_eq c c.
Proof. intros m sigma; apply req_refl. Qed.

Lemma comp_eq_sym c d : comp_eq c d -> comp_eq d c.
Proof. intros H m sigma; apply req_sym, H. Qed.

Lemma comp_eq_trans c d e : comp_eq c d -> comp_eq d e -> comp_eq c e.
Proof. intros H1 H2 m sigma; eapply req_trans; [apply H1 | apply H2]. Qed.

Lemma ceenv_refl rho : ceenv rho rho.
Proof. intros k; apply comp_eq_refl. Qed.

Lemma ceenv_sym rho rho' : ceenv rho rho' -> ceenv rho' rho.
Proof. intros H k; apply comp_eq_sym, H. Qed.

Lemma ceenv_trans rho rho' rho'' : ceenv rho rho' -> ceenv rho' rho'' -> ceenv rho rho''.
Proof. intros H1 H2 k; eapply comp_eq_trans; [apply H1 | apply H2]. Qed.

Lemma comp_eq_shift tau c d : comp_eq c d -> comp_eq (comp_shift tau c) (comp_shift tau d).
Proof. intros H m sigma; apply H. Qed.

Lemma comp_eq_ren xi c d : comp_eq c d -> comp_eq (cren xi c) (cren xi d).
Proof. intros H m sigma; apply req_ren, H. Qed.

Lemma ceenv_shift tau rho rho' : ceenv rho rho' -> ceenv (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros H k; apply comp_eq_shift, H. Qed.

Lemma ceenv_ren xi rho rho' : ceenv rho rho' -> ceenv (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros H k; apply comp_eq_ren, H. Qed.

Lemma ceenv_ccons x x' rho rho' :
  comp_eq x x' -> ceenv rho rho' -> ceenv (ccons x rho) (ccons x' rho').
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma comp_eq_eval t rho rho' delta delta' :
  ceenv rho rho' -> seq delta delta' -> comp_eq (ceval t rho delta) (ceval t rho' delta').
Proof. intros H Hd m; apply eval_ext; [intros k; exact (H k m) | exact Hd]. Qed.

Lemma comp_eq_unglue a e rho rho' delta delta' c c' : ceenv rho rho' -> seq delta delta' ->
  comp_eq c c' -> comp_eq (cunglue a e rho delta c) (cunglue a e rho' delta' c').
Proof.
  intros Hr Hd Hc m sigma; unfold cunglue.
  destruct (fuel_mono m m (le_n m)) as (_ & Hug & _).
  split; apply Hug; first [intros k s; apply Hr | exact Hd | apply seq_sym, Hd
                           | intros s; apply Hc].
Qed.

Lemma comp_eq_apply f rho rho' delta delta' x x' : ceenv rho rho' -> seq delta delta' ->
  comp_eq x x' -> comp_eq (capply f rho delta x) (capply f rho' delta' x').
Proof. intros Hr Hd Hx; apply comp_eq_eval; [apply ceenv_ccons |]; assumption. Qed.

(** * Regularity *)

Definition cereg (rho : cenv) : Prop := forall k, creg (rho k).

Lemma creg_shift tau c : creg c -> creg (comp_shift tau c).
Proof.
  intros (M & H); split; [apply cmono_shift, M |].
  intros m; apply vrel_shift; [apply H | apply seq_refl].
Qed.

Lemma creg_ren xi c : creg c -> creg (cren xi c).
Proof.
  intros (M & H); split; [apply cmono_ren, M |].
  intros m sigma sigma' Hs; apply rrel_ren, H, Hs.
Qed.

Lemma cereg_shift tau rho : cereg rho -> cereg (cenv_shift tau rho).
Proof. intros H k; apply creg_shift, H. Qed.

Lemma cereg_ren xi rho : cereg rho -> cereg (cenv_ren xi rho).
Proof. intros H k; apply creg_ren, H. Qed.

Lemma cereg_ccons x rho : creg x -> cereg rho -> cereg (ccons x rho).
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma cenv_mono_reg rho : cereg rho -> cenv_mono rho.
Proof. intros H k; apply H. Qed.

Lemma creg_unglue a e rho delta c : cereg rho -> creg c -> creg (cunglue a e rho delta c).
Proof.
  intros Hr (Mc & Hc); split; [apply cmono_unglue; [apply cenv_mono_reg |]; assumption |].
  intros m; unfold cunglue.
  apply (proj1 (proj2 (eval_vrel m))); [intros k; apply Hr | apply seq_refl | apply Hc].
Qed.

Lemma creg_eval t rho delta : cereg rho -> creg (ceval t rho delta).
Proof.
  intros H; split; [apply cmono_eval; intros k; apply H |].
  intros m; apply (proj1 (eval_vrel m)); [intros k; apply H | apply seq_refl].
Qed.

Lemma creg_apply f rho delta x : cereg rho -> creg x -> creg (capply f rho delta x).
Proof. intros Hr Hx; apply creg_eval, cereg_ccons; assumption. Qed.

(** * Composition of shifts *)

Lemma comp_eq_shift_comp sigma tau c :
  creg c -> comp_eq (comp_shift sigma (comp_shift tau c)) (comp_shift (dcomp sigma tau) c).
Proof. intros (_ & H) m s; apply rrel_req, H, dcomp_assoc. Qed.

Lemma ceenv_shift_comp sigma tau rho :
  cereg rho -> ceenv (cenv_shift sigma (cenv_shift tau rho)) (cenv_shift (dcomp sigma tau) rho).
Proof. intros H k; apply comp_eq_shift_comp, H. Qed.
