(** Equality of readings and of stages for C1b-SNe's evaluation:
    readings compared pointwise form an equivalence that reflection,
    [if] and reification respect, and stages compared pointwise one
    that composition and shifting of values respect.

    Source: Written here, for the domain of Evaluation.v. Stages and
    readings hold functions, so equality is read pointwise, [seq] for
    stages and [req] for readings, and no function extensionality is
    assumed; a value is used only where it reads pointwise equal stages
    alike ([vrel v v]).

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Evaluation, Stdlib.

    License: MIT. *)
From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Evaluation.
Import ListNotations.

(** * Equality of readings *)

Lemma req_refl a : req a a.
Proof. induction a; simpl; auto. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. revert b; induction a; intros []; simpl; auto. Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof.
  revert b c; induction a; intros [] []; simpl; intros; try contradiction;
    [congruence | eauto].
Qed.

Lemma rteq_refl A : rteq A A.
Proof. induction A; simpl; auto using req_refl. Qed.

Lemma rteq_sym A B : rteq A B -> rteq B A.
Proof. revert B; induction A; intros []; simpl; intuition auto using req_sym. Qed.

Lemma rteq_trans A B C : rteq A B -> rteq B C -> rteq A C.
Proof.
  revert B C; induction A; intros [] []; simpl; intros; try contradiction; auto.
  intuition eauto using req_trans.
Qed.

Lemma rapp_req a b r : req a b -> req (rapp a r) (rapp b r).
Proof. destruct a, b; simpl; intros; try contradiction; congruence || auto. Qed.

Lemma rline_rteq A B r : rteq A B -> rteq (rline A r) (rline B r).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend0_rteq A B : rteq A B -> req (rend0 A) (rend0 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend1_rteq A B : rteq A B -> req (rend1 A) (rend1 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rreflect_rteq A B e : rteq A B -> req (rreflect A e) (rreflect B e).
Proof.
  revert B e; induction A as [| L IH a0 a1]; intros [| L' a0' a1'] e;
    simpl; try contradiction; auto.
  intros (HL & H0 & H1) [| | j]; auto.
Qed.

Lemma rif_req b b' a1 a1' a2 a2' n n' :
  req b b' -> req a1 a1' -> req a2 a2' -> (forall e, req (n e) (n' e)) ->
  req (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b, b'; simpl; intros; try contradiction; subst; [| reflexivity].
  destruct t0; auto.
Qed.

(** * Equality of stages *)

Definition seq (sigma tau : stage) : Prop := forall n, sigma n = tau n.

(** [v] and [w] agree on equal stages; [vrel v v] says that [v] reads
    pointwise equal stages alike. *)
Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> req (v sigma) (w sigma').
Definition trel (T T' : sty) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rteq (T sigma) (T' sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall n, vrel (rho n) (rho' n).

Lemma seq_refl sigma : seq sigma sigma.
Proof. intros n; reflexivity. Qed.

Lemma seq_sym sigma tau : seq sigma tau -> seq tau sigma.
Proof. intros H n; auto. Qed.

Lemma dsubst_seq sigma tau r : seq sigma tau -> dsubst sigma r = dsubst tau r.
Proof. intros H; destruct r; simpl; auto. Qed.

Lemma dcomp_seq sigma sigma' tau tau' :
  seq sigma sigma' -> seq tau tau' -> seq (dcomp sigma tau) (dcomp sigma' tau').
Proof. intros H1 H2 n; unfold dcomp; rewrite H2; now apply dsubst_seq. Qed.

Lemma dcomp_assoc sigma tau delta :
  seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta)).
Proof. intros n; unfold dcomp; now rewrite dsubst_comp. Qed.

Lemma dcomp_id_l sigma : seq (dcomp dvar sigma) sigma.
Proof. intros n; apply dsubst_id. Qed.

Lemma dcomp_id_r sigma : seq (dcomp sigma dvar) sigma.
Proof. intros n; reflexivity. Qed.

Lemma dscons_seq r sigma tau : seq sigma tau -> seq (dscons r sigma) (dscons r tau).
Proof. intros H [| n]; simpl; auto. Qed.

Lemma dscons_dshift r sigma x : dsubst (dscons r sigma) (dsubst dshift x) = dsubst sigma x.
Proof. destruct x; reflexivity. Qed.

Lemma vrel_sym v w : vrel v w -> vrel w v.
Proof. intros H s s' Hs; apply req_sym, H, seq_sym, Hs. Qed.

Lemma vrel_trans u v w : vrel u v -> vrel v w -> vrel u w.
Proof. intros H1 H2 s s' Hs; eapply req_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma trel_sym T T' : trel T T' -> trel T' T.
Proof. intros H s s' Hs; apply rteq_sym, H, seq_sym, Hs. Qed.

Lemma trel_trans T T' T'' : trel T T' -> trel T' T'' -> trel T T''.
Proof. intros H1 H2 s s' Hs; eapply rteq_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma trel_shift T T' sigma sigma' :
  trel T T' -> seq sigma sigma' -> trel (tshift sigma T) (tshift sigma' T').
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma vshift_comp v sigma tau :
  vrel v v -> vrel (vshift (dcomp sigma tau) v) (vshift sigma (vshift tau v)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma tshift_comp T sigma tau :
  trel T T -> trel (tshift (dcomp sigma tau) T) (tshift sigma (tshift tau T)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs n; now apply vrel_shift. Qed.

Lemma erel_vcons v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (vcons v rho) (vcons v' rho').
Proof. intros H1 H2 [| n]; simpl; auto. Qed.

Lemma vrel_dummy : vrel vdummy vdummy.
Proof. intros s s' _; reflexivity. Qed.

(** * Reification respects equality *)

Lemma reify_ext s v w : (forall sigma, req (v sigma) (w sigma)) -> reify s v = reify s w.
Proof.
  revert v w; induction s as [| s IH]; intros v w H; simpl.
  - specialize (H dvar); destruct (v dvar), (w dvar); simpl in *; try contradiction; auto.
  - f_equal; apply IH; intros sigma; apply rapp_req, H.
Qed.

Lemma reifyty_ext s T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> reifyty s T = reifyty s T'.
Proof.
  revert T T'; induction s as [| s IH]; intros T T' H; simpl; [reflexivity |].
  f_equal; [apply IH; intros sigma; apply rline_rteq, H | apply reify_ext ..];
    intros sigma; [apply rend0_rteq | apply rend1_rteq]; apply H.
Qed.

Lemma reify_vrel s v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> reify s (vshift sigma v) = reify s (vshift sigma' w).
Proof. intros H Hs; apply reify_ext; intros k; apply H, dcomp_seq; auto using seq_refl. Qed.

Lemma reifyty_trel s T T' sigma sigma' :
  trel T T' -> seq sigma sigma' ->
  reifyty s (tshift sigma T) = reifyty s (tshift sigma' T').
Proof. intros H Hs; apply reifyty_ext; intros k; apply H, dcomp_seq; auto using seq_refl. Qed.

