(** Pointwise equality and regularity of C1c's computations: [ceq], the
    pointwise equality [req] of ReadingLaws.v at each fuel and stage, for
    computations and their environments, and regularity ([creg] of
    NbePer.v) of environments; both preserved by shifting by a stage,
    renaming, application, the projections, path application and
    evaluation; and shifting twice is shifting by the composite, for a
    regular computation.

    Source: Written here, following C1c's Fuel.v, whose monotonicity at
    one fuel gives [ceq], and EvalStageExt.v, whose [eval_vrel] gives
    regularity; lifted to the computations of Computations.v. Why both:
    the relations of NbePer.v ask their computations to be regular, and
    are compared along [ceq], which renaming respects only up to [req].

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbePer, CartesianPiSigma.EvalStageExt,
    CartesianPiSigma.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianPiSigma Require Import Fuel EvalStageExt.
From Loquat.CartesianPiSigma Require Export NbePer.

(** * Pointwise equality *)

Definition ceq (c d : comp) : Prop := forall m sigma, req (c m sigma) (d m sigma).
Definition ceenv (rho rho' : cenv) : Prop := forall k, ceq (rho k) (rho' k).

Lemma ceq_refl c : ceq c c.
Proof. intros m sigma; apply req_refl. Qed.

Lemma ceq_sym c d : ceq c d -> ceq d c.
Proof. intros H m sigma; apply req_sym, H. Qed.

Lemma ceq_trans c d e : ceq c d -> ceq d e -> ceq c e.
Proof. intros H1 H2 m sigma; eapply req_trans; [apply H1 | apply H2]. Qed.

Lemma ceenv_refl rho : ceenv rho rho.
Proof. intros k; apply ceq_refl. Qed.

Lemma ceenv_sym rho rho' : ceenv rho rho' -> ceenv rho' rho.
Proof. intros H k; apply ceq_sym, H. Qed.

Lemma ceq_shift tau c d : ceq c d -> ceq (cshift tau c) (cshift tau d).
Proof. intros H m sigma; apply H. Qed.

Lemma ceq_ren xi c d : ceq c d -> ceq (cren xi c) (cren xi d).
Proof. intros H m sigma; apply req_ren, H. Qed.

Lemma ceenv_shift tau rho rho' : ceenv rho rho' -> ceenv (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros H k; apply ceq_shift, H. Qed.

Lemma ceenv_ren xi rho rho' : ceenv rho rho' -> ceenv (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros H k; apply ceq_ren, H. Qed.

Lemma ceenv_ccons x x' rho rho' : ceq x x' -> ceenv rho rho' -> ceenv (ccons x rho) (ccons x' rho').
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma ceq_app f f' x x' : ceq f f' -> ceq x x' -> ceq (capp f x) (capp f' x').
Proof.
  intros Hf Hx m sigma; destruct (fuel_mono m m (le_n m)) as (_ & Hap & _).
  split; apply Hap; try apply Hf; intros s; apply Hx.
Qed.

Lemma ceq_fst c d : ceq c d -> ceq (cfst c) (cfst d).
Proof. intros H m sigma; apply req_fst, H. Qed.

Lemma ceq_snd c d : ceq c d -> ceq (csnd c) (csnd d).
Proof. intros H m sigma; apply req_snd, H. Qed.

Lemma ceq_papp c d r : ceq c d -> ceq (cpapp c r) (cpapp d r).
Proof.
  intros H m sigma; destruct (fuel_mono m m (le_n m)) as (_ & _ & Hpa & _).
  split; apply Hpa, H.
Qed.

Lemma ceq_eval t rho rho' delta delta' :
  ceenv rho rho' -> seq delta delta' -> ceq (ceval t rho delta) (ceval t rho' delta').
Proof. intros H Hd m; apply eval_ext; [intros k; exact (H k m) | exact Hd]. Qed.

(** * Regularity *)

Definition cereg (rho : cenv) : Prop := forall k, creg (rho k).

Lemma creg_shift tau c : creg c -> creg (cshift tau c).
Proof. intros H m; apply vrel_shift; [apply H | apply seq_refl]. Qed.

Lemma creg_ren xi c : creg c -> creg (cren xi c).
Proof. intros H m sigma sigma' Hs; apply rrel_ren, H, Hs. Qed.

Lemma cereg_shift tau rho : cereg rho -> cereg (cenv_shift tau rho).
Proof. intros H k; apply creg_shift, H. Qed.

Lemma cereg_ren xi rho : cereg rho -> cereg (cenv_ren xi rho).
Proof. intros H k; apply creg_ren, H. Qed.

Lemma cereg_ccons x rho : creg x -> cereg rho -> cereg (ccons x rho).
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma creg_app f x : creg f -> creg x -> creg (capp f x).
Proof.
  intros Hf Hx m sigma sigma' Hs; apply (proj1 (proj2 (eval_vrel m))).
  - apply Hf, Hs.
  - apply vrel_shift; [apply Hx | exact Hs].
Qed.

Lemma creg_fst c : creg c -> creg (cfst c).
Proof. intros H m sigma sigma' Hs; apply rrel_fst, H, Hs. Qed.

Lemma creg_snd c : creg c -> creg (csnd c).
Proof. intros H m sigma sigma' Hs; apply rrel_snd, H, Hs. Qed.

Lemma creg_papp c r : creg c -> creg (cpapp c r).
Proof.
  intros H m sigma sigma' Hs; unfold cpapp; rewrite (dsubst_seq _ _ r Hs).
  apply (proj1 (proj2 (proj2 (eval_vrel m)))), H, Hs.
Qed.

Lemma creg_eval t rho delta : cereg rho -> creg (ceval t rho delta).
Proof. intros H m; apply (proj1 (eval_vrel m)); [intros k; apply H | apply seq_refl]. Qed.

(** * Composition of shifts *)

Lemma ceq_shift_comp sigma tau c :
  creg c -> ceq (cshift sigma (cshift tau c)) (cshift (dcomp sigma tau) c).
Proof. intros H m s; apply rrel_req, H, dcomp_assoc. Qed.

Lemma ceenv_shift_comp sigma tau rho :
  cereg rho -> ceenv (cenv_shift sigma (cenv_shift tau rho)) (cenv_shift (dcomp sigma tau) rho).
Proof. intros H k; apply ceq_shift_comp, H. Qed.
