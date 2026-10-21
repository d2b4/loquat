(** Kan composition in C1b's model (NbeModel.v): the rule for [com]
    and its equations where the cofibration holds, along a trivial
    direction and at canonical booleans ([E_com_tube], [E_com_refl],
    [E_com_true], [E_com_false]), from the laws of [vcom] on readings
    (VcomTyping.v), as NbeRules.v gives the other rules of C1b's
    judgments.

    Source: Written here, extending NbeRules.v; no source. The
    equation for path types and congruence of composition are in
    NbeComEq.v.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.VcomTyping, CartesianPaths.NbeRules,
    CartesianPaths.Fundamental, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export VcomTyping NbeRules.
From Loquat.CartesianPaths Require Import Fundamental.
Import ListNotations.

(** * Composition in the model *)

(** The line and the tube of a composition, read with its direction
    at [R], are its type and term at the stage [R] and the current
    dimensions. *)
Lemma com_stage_seq R D : seq (dcomp (dscons R dvar) (dup D)) (dscons R D).
Proof.
  intros [| n]; [reflexivity |]. unfold dcomp, dup; cbn [dscons].
  now rewrite dscons_dshift, dsubst_id.
Qed.

Lemma com_env_erel R rho :
  erel rho rho -> erel (venv (dscons R dvar) (venv dshift rho)) rho.
Proof.
  intros H n k k' Hk; unfold venv, vshift. apply H.
  intros m; unfold dcomp; cbn. apply Hk.
Qed.

Lemma eval_com_stage t rho delta sigma R :
  erel rho rho ->
  req (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) (dscons R dvar))
    (eval t (venv sigma rho) (dscons R (dcomp sigma delta)) dvar).
Proof.
  intros He. assert (He' : erel (venv sigma rho) (venv sigma rho))
    by (apply erel_venv; auto using seq_refl).
  eapply req_trans; [apply eval_stage, erel_venv; auto using seq_refl |].
  apply (eval_ext t _ _ _ _ (com_env_erel R _ He') (com_stage_seq R _) dvar dvar (seq_refl _)).
Qed.

Lemma evalty_com_stage A rho delta sigma R :
  erel rho rho ->
  rteq (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) (dscons R dvar))
    (evalty A (venv sigma rho) (dscons R (dcomp sigma delta)) dvar).
Proof.
  intros He. assert (He' : erel (venv sigma rho) (venv sigma rho))
    by (apply erel_venv; auto using seq_refl).
  eapply rteq_trans; [apply evalty_stage, erel_venv; auto using seq_refl |].
  apply (evalty_ext A _ _ _ _ (com_env_erel R _ He') (com_stage_seq R _) dvar dvar (seq_refl _)).
Qed.

(** The premises of C1b's rule for [com], read in the model. *)
Definition com_premises phi delta A r a t b rho : Prop :=
  (forall sigma, sat (dcomp sigma delta) phi ->
     wf (cshift_ctx phi) (dup (dcomp sigma delta)) (shape_of A)
       (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))) /\
  (forall sigma, sat (dcomp sigma delta) phi ->
     typed (cshift a :: cshift_ctx phi) (dup (dcomp sigma delta)) (shape_of A)
       (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))
       (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))) /\
  typed phi delta (shape_of (ty_dsubst1 r A)) (evalty (ty_dsubst1 r A) rho delta)
    (eval b rho delta) /\
  (forall sigma, sat (dcomp sigma delta) (a :: phi) ->
     req (eval (tm_dsubst1 r t) rho delta sigma) (eval b rho delta sigma)).

(** At a stage that satisfies the hypotheses, the composition is well
    typed, and is its tube at the target where the cofibration holds. *)
Lemma sem_com_stage phi delta A r r' a t b rho sigma :
  erel rho rho -> com_premises phi delta A r a t b rho ->
  sat (dcomp sigma delta) phi ->
  rtyped (shape_of A) (evalty (ty_dsubst1 r' A) rho delta sigma)
    (eval (com A r r' a t b) rho delta sigma) /\
  (entails [] (csubst (dcomp sigma delta) a) ->
   req (eval (com A r r' a t b) rho delta sigma) (eval (tm_dsubst1 r' t) rho delta sigma)).
Proof.
  intros He (HA & Ht & Hb & Htb) Hs.
  rewrite (shape_of_dsubst _ A : shape_of (ty_dsubst1 r A) = _) in Hb. specialize (Hb sigma Hs). simpl.
  assert (Hphi : forall tau, sat (dcomp tau (dup (dcomp sigma delta))) (cshift_ctx phi))
    by (intros tau; exact (sat_comp _ tau _ (sat_up _ _ Hs))).
  match goal with |- context [vcom ?s0 ?T0 ?r0 ?r1 ?a0 ?t0 ?b0] =>
    destruct (vcom_typed s0 T0 r0 r1 a0 t0 b0) as [Hv Hv']; [| | | | split] end.
  - intros tau; apply (HA sigma Hs tau (Hphi tau)).
  - intros tau Hd; apply (Ht sigma Hs tau). apply sat_cons; [apply Hphi |].
    rewrite <- csubst_up_shift, csubst_comp in Hd. exact (decide_sound _ _ Hd).
  - eapply rtyped_rteq; [eapply rtyped_req; [exact Hb |] |].
    + apply (eval_ext b _ _ _ _ He (seq_refl _)). apply seq_sym, dcomp_id_l.
    + eapply rteq_trans; [apply evalty_dsubst1, He | apply rteq_sym, evalty_com_stage, He].
  - intros Hd. eapply req_trans; [apply eval_com_stage, He |].
    eapply req_trans; [apply req_sym, eval_dsubst1, He |].
    eapply req_trans; [apply Htb, sat_cons; [exact Hs | exact (decide_sound _ _ Hd)] |].
    apply (eval_ext b _ _ _ _ He (seq_refl _)). apply seq_sym, dcomp_id_l.
  - eapply rtyped_rteq; [exact Hv |].
    eapply rteq_trans; [apply evalty_com_stage, He | apply rteq_sym, evalty_dsubst1, He].
  - intros Ha. eapply req_trans; [apply Hv'; exact (decide_complete _ _ Ha) |].
    eapply req_trans; [apply eval_com_stage, He | apply req_sym, eval_dsubst1, He].
Qed.

(** The rule of the model for [com]. *)
Lemma sem_com phi delta A r r' a t b rho :
  erel rho rho -> com_premises phi delta A r a t b rho ->
  typed phi delta (shape_of (ty_dsubst1 r' A)) (evalty (ty_dsubst1 r' A) rho delta)
    (eval (com A r r' a t b) rho delta).
Proof.
  intros He Hp sigma Hs; rewrite (shape_of_dsubst _ A : shape_of (ty_dsubst1 r' A) = _).
  exact (proj1 (sem_com_stage _ _ _ _ r' _ _ _ _ _ He Hp Hs)).
Qed.

(** Where the cofibration holds, the composition is its tube at the
    target ([E_com_tube]). *)
Lemma sem_com_tube phi delta A r r' a t b rho sigma :
  erel rho rho -> com_premises phi delta A r a t b rho ->
  sat (dcomp sigma delta) phi -> entails phi a ->
  req (eval (com A r r' a t b) rho delta sigma) (eval (tm_dsubst1 r' t) rho delta sigma).
Proof.
  intros He Hp Hs Ha.
  exact (proj2 (sem_com_stage _ _ _ _ r' _ _ _ _ _ He Hp Hs) (sat_entails _ _ _ Hs Ha)).
Qed.

(** Dimensions equal under [φ] are equal at a stage that satisfies
    [φ]. *)
Lemma stage_dim_eq phi delta sigma r r' :
  sat (dcomp sigma delta) phi -> entails phi (ceq r r') ->
  dsubst sigma (dsubst delta r) = dsubst sigma (dsubst delta r').
Proof.
  intros Hs Hr. apply decide_nil_eq, decide_complete. rewrite <- !dsubst_dcomp.
  exact (sat_entails _ _ _ Hs Hr).
Qed.

(** Along a trivial direction, the composition is its base
    ([E_com_refl]). *)
Lemma sem_com_refl phi delta A r r' a t b rho sigma :
  erel rho rho ->
  typed phi delta (shape_of (ty_dsubst1 r A)) (evalty (ty_dsubst1 r A) rho delta)
    (eval b rho delta) ->
  sat (dcomp sigma delta) phi -> entails phi (ceq r r') ->
  req (eval (com A r r' a t b) rho delta sigma) (eval b rho delta sigma).
Proof.
  intros He Hb Hs Hr. rewrite (shape_of_dsubst _ A : shape_of (ty_dsubst1 r A) = _) in Hb.
  assert (E := stage_dim_eq _ _ _ _ _ Hs Hr).
  assert (Hw : req (eval b rho delta (dcomp dvar sigma)) (eval b rho delta sigma))
    by (apply (eval_ext b _ _ _ _ He (seq_refl _)), dcomp_id_l).
  simpl; rewrite <- E. eapply req_trans; [| exact Hw].
  apply (vcom_refl _ (evalty (ty_dsubst1 r A) rho delta sigma)).
  eapply rtyped_req; [apply Hb, Hs | apply req_sym, Hw].
Qed.

(** At [bool], a composition whose tube and base equal the same
    canonical boolean is that boolean ([E_com_true], [E_com_false]). *)
Lemma sem_com_canon phi delta r r' a t b rho c sigma :
  (c = ttrue \/ c = tfalse) ->
  (forall tau, sat (dcomp tau (dup (dcomp sigma delta))) (cshift a :: cshift_ctx phi) ->
     req (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) tau) (RNf c)) ->
  req (eval b rho delta sigma) (RNf c) ->
  erel rho rho -> sat (dcomp sigma delta) phi ->
  req (eval (com TBool r r' a t b) rho delta sigma) (RNf c).
Proof.
  intros Hc Ht Hb He Hs; cbn [eval]. apply vcom_canon; [exact Hc | |].
  - intros tau Hd; apply Ht, sat_cons; [exact (sat_comp _ tau _ (sat_up _ _ Hs)) |].
    rewrite <- csubst_up_shift, csubst_comp in Hd. exact (decide_sound _ _ Hd).
  - eapply req_trans; [| exact Hb].
    apply (eval_ext b _ _ _ _ He (seq_refl _)), dcomp_id_l.
Qed.
