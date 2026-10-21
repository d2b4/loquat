(** The model of C1b's judgments in the domain of its evaluation
    (Domain.v, Evaluation.v), toward the completeness of normalization
    by evaluation, over the well-typed readings of TypedReadings.v:
    values are well typed at the stages that satisfy the cofibration
    hypotheses; and environments that fit a context are closed under
    the shift past a binder of a dimension.

    Source: Written here, following CartesianPaths_SNe's Model.v
    (C1b-SNe), whose sources are Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.1 (the
    PER model, pp. 23-26) and §6.2 (p. 27). Departures from C1b-SNe:
    - Judgments hold under cofibration hypotheses, so values are asked
      to be well typed, and types well formed, only at the stages that
      satisfy them ([sat] of Fundamental.v), as in the computability
      predicates of Computability.v.
    - The name [nbe_good] stands for C1b-SNe's [good], which
      Consistency.v already uses.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.EvalStage, CartesianPaths.TypedReadings,
    CartesianPaths.Fundamental, CartesianPaths.Induction,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export EvalStage TypedReadings.
From Loquat.CartesianPaths Require Import Fundamental Induction.
Import ListNotations.

(** * Stages that satisfy the hypotheses *)

Lemma sat_seq rho rho' phi : seq rho rho' -> sat rho phi -> sat rho' phi.
Proof. intros E H c Hc. rewrite <- (csubst_seq _ _ c E). apply H, Hc. Qed.

Lemma sat_unshift rho r phi :
  sat (dscons r rho) (cshift_ctx phi) -> sat rho phi.
Proof.
  intros H c Hc. assert (Hc' : In (cshift c) (cshift_ctx phi))
    by (apply in_map, Hc).
  specialize (H _ Hc'). unfold cshift in H; rewrite csubst_comp in H.
  rewrite (csubst_ext _ rho) in H; [exact H | reflexivity].
Qed.

(** * Well-typed values *)

(** [typed φ δ s T v]: at every stage over [δ] that satisfies [φ], [v]
    reads well typed at [T]. *)
Definition typed (phi : list cof) (delta : stage) (s : shape) (T : tval)
  (v : val) : Prop :=
  forall sigma, sat (dcomp sigma delta) phi -> rtyped s (T sigma) (v sigma).

Definition wf (phi : list cof) (delta : stage) (s : shape) (T : tval) : Prop :=
  forall sigma, sat (dcomp sigma delta) phi -> rwf s (T sigma).

(** An environment fits [Γ] under [φ] at [δ] when its values read
    pointwise equal stages alike and each is well typed at its
    variable's type. *)
Definition nbe_good (phi : list cof) (Gamma : list ty) (rho : nat -> val)
  (delta : stage) : Prop :=
  erel rho rho /\
  forall n A, in_ctx Gamma n A ->
    typed phi delta (shape_of A) (evalty A rho delta) (rho n).

Lemma typed_vrel phi delta s T T' v v' :
  typed phi delta s T v -> trel T T' -> vrel v v' -> typed phi delta s T' v'.
Proof.
  intros H HT Hv sigma Hs. eapply rtyped_rteq; [eapply rtyped_req |].
  - apply H, Hs.
  - apply Hv, seq_refl.
  - apply HT, seq_refl.
Qed.

Lemma wf_trel phi delta s T T' :
  wf phi delta s T -> trel T T' -> wf phi delta s T'.
Proof.
  intros H HT sigma Hs. eapply rwf_rteq; [apply H, Hs | apply HT, seq_refl].
Qed.

(** A value typed over [δ] is typed over any stage [τ] after it. *)
Lemma typed_shift phi delta tau s T v :
  typed phi delta s T v ->
  typed phi (dcomp tau delta) s (tshift tau T) (vshift tau v).
Proof.
  intros H sigma Hs. apply H. eapply sat_seq; [| exact Hs].
  intros n. unfold dcomp. symmetry. apply dsubst_dcomp.
Qed.

(** * Environments under a binder of a dimension *)

Lemma nbe_good_dshift phi Gamma rho delta sigma r :
  nbe_good phi Gamma rho delta ->
  nbe_good (cshift_ctx phi) (dshift_ctx Gamma) (venv sigma rho)
    (dscons r (dcomp sigma delta)).
Proof.
  intros [He Hg]; split; [apply erel_venv; auto using seq_refl |].
  intros n B HB k Hk; destruct (in_ctx_dshift_inv _ _ _ HB) as (A & HA & ->).
  unfold ty_dshift; rewrite shape_of_dsubst.
  assert (Hk' : sat (dcomp (dcomp k sigma) delta) phi).
  { apply (sat_unshift _ (dsubst k r)). eapply sat_seq; [| exact Hk].
    intros [| m]; [reflexivity |]. symmetry; apply dsubst_dcomp. }
  eapply rtyped_rteq; [apply (Hg _ _ HA (dcomp k sigma) Hk') |].
  eapply rteq_trans; [apply (evalty_nat A rho delta sigma He), seq_refl |].
  apply rteq_sym; eapply rteq_trans;
    [apply (evalty_dsubst A _ _ _ (erel_venv _ _ _ _ He (seq_refl _))),
       seq_refl |].
  apply evalty_ext;
    [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl].
Qed.
