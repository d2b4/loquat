(** C1b's evaluation commutes with substitution of terms: a substituted
    term evaluates as the term in the environment of the evaluated
    substitution.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §5.3
    (p. 21), whose evaluation of an explicit substitution [t[σ]] is by
    definition [t] in the environment of the evaluated [σ]; C1b's
    substitution is an operation on syntax, so the equation is proved,
    up to pointwise equality. Departures: under a binder of a
    dimension the substitution is shifted ([dlift]), which evaluation
    absorbs into the stage (EvalSubst.v, EvalLaws.v); under the motive
    of [if] it is lifted ([up]), which evaluation absorbs by renaming
    of values (EvalRen.v).

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.EvalRen, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export EvalRen.
Import ListNotations.

(** * Environments of substitutions *)

Lemma erel_subst tau rho delta :
  erel rho rho -> erel (fun n => eval (tau n) rho delta) (fun n => eval (tau n) rho delta).
Proof. intros H n; apply eval_ext; auto using seq_refl. Qed.

(** The environment of a substitution under a binder of a dimension. *)
Lemma env_dlift tau rho rho' delta X kappa kappa' :
  erel rho rho -> erel rho' (venv kappa rho) -> seq (dcomp X dshift) (dcomp kappa delta) ->
  seq kappa kappa' ->
  erel (fun n => eval (tm_dshift (tau n)) rho' X) (venv kappa' (fun n => eval (tau n) rho delta)).
Proof.
  intros HR H' HX Hk n.
  assert (R' : erel rho' rho') by (intros m; eapply vrel_trans; [apply H' | apply vrel_sym, H']).
  eapply vrel_trans; [apply eval_dsubst, R' |].
  eapply vrel_trans; [apply eval_ext; [exact H' | exact HX] |].
  eapply vrel_trans; [apply vrel_sym, eval_nat, HR |].
  apply vrel_shift; [apply eval_ext; auto using seq_refl | exact Hk].
Qed.

Lemma env_dlift_com tau rho delta s s' :
  erel rho rho -> seq s s' ->
  erel (fun n => eval (tm_dshift (tau n)) (venv dshift (venv s rho)) (dup (dcomp s delta)))
    (venv dshift (venv s' (fun n => eval (tau n) rho delta))).
Proof.
  intros HR Hs n; eapply vrel_trans;
    [apply (env_dlift tau rho _ delta _ (dcomp dshift s) (dcomp dshift s')) |].
  - exact HR.
  - intros m; apply vrel_sym, erel_venv_comp; auto using seq_refl.
  - intros m; unfold dcomp; simpl; rewrite dsubst_comp; reflexivity.
  - apply dcomp_seq; auto using seq_refl.
  - apply erel_venv_comp; [apply erel_subst, HR | apply seq_refl].
Qed.

(** * Substitution of terms *)

Lemma eval_subst_all :
  (forall A tau rho delta, erel rho rho ->
     trel (evalty (ty_subst tau A) rho delta)
       (evalty A (fun n => eval (tau n) rho delta) delta)) /\
  (forall t tau rho delta, erel rho rho ->
     vrel (eval (tm_subst tau t) rho delta)
       (eval t (fun n => eval (tau n) rho delta) delta)).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply (H (dlift tau) (venv s rho)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply evalty_ext; [| apply dscons_seq, dcomp_seq; auto using seq_refl | apply seq_refl].
    apply (env_dlift tau rho _ delta _ s s'); auto.
    + intros m; apply vrel_shift; [apply H2 | apply seq_refl].
    + intros m; reflexivity.
  - (* var *) apply eval_ext; auto using seq_refl.
  - (* tif *)
    rewrite shape_of_subst; apply if_req0; auto.
    + eapply trel_trans; [apply H; apply erel_econs; [apply eval_ext |]; auto using seq_refl |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply H0; auto |]; simpl.
      apply (eval_ren (tau n) S (econs (eval (tm_subst tau t0) rho delta) rho) delta).
      apply erel_econs; [apply eval_ext |]; auto using seq_refl.
    + eapply trel_trans;
        [apply H; apply erel_econs; [apply vrel_var0 | apply erel_vren; auto] |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply vrel_var0 |]; simpl.
      eapply vrel_trans;
        [apply (eval_ren (tau n) S (econs vvar0 (fun n => vren S (rho n))) delta);
         apply erel_econs; [apply vrel_var0 | apply erel_vren; auto] |].
      apply eval_vren, H3.
  - (* plam *)
    intros r; eapply req_trans;
      [apply (H (dlift tau) (venv s rho)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [| apply dscons_seq, dcomp_seq; auto using seq_refl | apply seq_refl].
    apply (env_dlift tau rho _ delta _ s s'); auto.
    + intros m; apply vrel_shift; [apply H0 | apply seq_refl].
    + intros m; reflexivity.
  - (* papp *) rewrite (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    rewrite shape_of_subst, !(dsubst_seq _ _ _ Hs),
      (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    assert (Hr : erel (venv dshift (venv s rho)) (venv dshift (venv s rho)))
      by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
    apply vcom_rel.
    + eapply trel_trans; [apply (H (dlift tau)), Hr |].
      apply evalty_ext; [apply env_dlift_com | apply dup_seq, dcomp_seq]; auto using seq_refl.
    + eapply vrel_trans; [apply (H0 (dlift tau)), Hr |].
      apply eval_ext; [apply env_dlift_com | apply dup_seq, dcomp_seq]; auto using seq_refl.
    + apply vrel_shift; [apply H1 |]; auto.
  - (* tsplit *)
    rewrite (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_subst A tau rho delta :
  erel rho rho ->
  trel (evalty (ty_subst tau A) rho delta) (evalty A (fun n => eval (tau n) rho delta) delta).
Proof. apply eval_subst_all. Qed.

Lemma eval_subst t tau rho delta :
  erel rho rho ->
  vrel (eval (tm_subst tau t) rho delta) (eval t (fun n => eval (tau n) rho delta) delta).
Proof. apply eval_subst_all. Qed.

(** The motive of [if] at a term. *)
Corollary evalty_subst1 C u rho delta :
  erel rho rho ->
  trel (evalty (ty_subst1 u C) rho delta) (evalty C (econs (eval u rho delta) rho) delta).
Proof.
  intros H; eapply trel_trans; [apply evalty_subst, H |].
  apply evalty_ext; [| apply seq_refl].
  intros [| n]; simpl; [apply eval_ext; auto using seq_refl | apply H].
Qed.
