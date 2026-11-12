(** Kan composition at [bool] in C5's evaluation, read at one stage: its
    unfolding at one fuel, its tube read at a later stage of the
    direction and the outer dimensions as the tube at that stage, up to
    one fuel, readings that settle from some fuel on, and a stuck
    composition, which reads a normal form when its base and its tube at
    the clauses of its canonical cofibration that are not absurd do, and
    a boolean only when they all read it. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeComStage.v
    (CartesianUniverses), whose header gives the sources. Departure:
    C5's stuck composition (DomainCom.v) reads its tube at the clauses of
    the shifted canonical cofibration, at each clause's unifier, and at
    an absurd clause ([clause_ok] false) not at all, where C4's reads it
    at the faces of the cofibration under [dup]; the laws of stuck
    compositions are restated over those clauses.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeShiftLaws NbeCofReadings NbeReflectBool.
From Loquat.CartesianTarget Require Import EvalStage.
Import ListNotations.

(** * Composition at [bool] at one fuel *)

Lemma eval_com_bool n r r' a t b rho delta sigma :
  eval (S n) (com TBool r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else rstuck (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta sigma).
Proof. reflexivity. Qed.

(** * The tube at a stage *)

Lemma com_env_shift rho sigma k :
  erel rho rho ->
  erel (venv k (venv dshift (venv sigma rho))) (venv (dcomp (fun n => k (S n)) sigma) rho).
Proof.
  intros H n m m' Hm; unfold venv, vshift; apply H; intros i; unfold dcomp.
  rewrite !dsubst_comp; apply dsubst_seq; intros j; cbn; apply dsubst_seq, Hm.
Qed.

(** The tube of a composition read at [σ], at a stage [k] of the
    direction and the outer dimensions, is the tube at [k 0] and the
    stage [k ∘ σ]. *)
Lemma com_tube_at n t rho delta sigma k :
  erel rho rho ->
  rrel (eval n t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) k)
    (eval n t (venv (dcomp (fun i => k (S i)) sigma) rho)
       (dscons (k 0) (dcomp (dcomp (fun i => k (S i)) sigma) delta)) dvar).
Proof.
  intros He.
  assert (He' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply rrel_trans; [apply eval_stage, He' |].
  apply (proj1 (eval_vrel n)); [apply com_env_shift, He | | apply seq_refl].
  intros i; rewrite (dcomp_dup_r_seq k _ i); destruct i; [reflexivity |]; cbn [dscons].
  symmetry; apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

Lemma ctube_seq t rho delta sigma sigma' x m : cereg rho -> seq sigma sigma' ->
  vrel (ctube t rho delta sigma x m) (ctube t rho delta sigma' x m).
Proof.
  intros G Hs; unfold ctube, ceval; apply (proj1 (eval_vrel m)).
  - intros k; apply vrel_shift; [apply (proj2 (G k)) | exact Hs].
  - apply dscons_seq, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

Lemma ctube_stage t rho delta sigma x s m : cereg rho ->
  rrel (ctube t rho delta sigma x m s) (ctube t rho delta (dcomp s sigma) (dsubst s x) m dvar).
Proof.
  intros G; unfold ctube, ceval.
  assert (He : erel (cat (cenv_shift sigma rho) m) (cat (cenv_shift sigma rho) m))
    by (intros k; apply vrel_shift; [apply (proj2 (G k)) | apply seq_refl]).
  eapply rrel_trans; [apply eval_stage, He |].
  apply (proj1 (eval_vrel m)); [| | apply seq_refl].
  - intros k u u' Hu; apply (proj2 (G k)), dcomp_assoc_seq, Hu.
  - intros [| i]; [reflexivity |]; unfold dcomp; cbn [dscons]; apply dsubst_comp.
Qed.

(** Inside a composition read at one fuel, the tube is read between
    the tube at that fuel and the next. *)
Lemma com_tube_le n t rho delta sigma k : cereg rho ->
  rle (ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) n dvar)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) k) /\
  rle (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) k)
    (ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) (S n) dvar).
Proof.
  intros G.
  assert (He : erel (cat rho (S n)) (cat rho (S n))) by (intros j; apply (proj2 (G j))).
  destruct (rrel_req _ _ (com_tube_at n t _ delta sigma k He)) as (L1 & L2); split.
  - eapply rle_trans; [| exact L2]; unfold ctube, ceval; apply eval_le; [lia |].
    intros j; apply vle_shift, (proj1 (G j)); lia.
  - eapply rle_trans; [exact L1 |]; unfold ctube, ceval; apply eval_le; [lia | apply env_le_refl].
Qed.

(** * Readings from some fuel on *)

(** C3's laws of [evnf] (C3's NbePer.v), as C4's NbeComStage.v
    states them. *)
Lemma evnf_sandwich f g x : (forall n, rle (f n) (g n)) -> (forall n, rle (g n) (f (S n))) ->
  evnf f x <-> evnf g x.
Proof.
  intros H1 H2; split; intros (m & H).
  - exists m; intros m' Hm; apply (rnfo_le _ _ (H1 m') _), H, Hm.
  - exists (S m); intros [| m'] Hm; [lia |]; apply (rnfo_le _ _ (H2 m') _), H; lia.
Qed.

Lemma evnf_succ g x : evnf g x <-> evnf (fun n => g (S n)) x.
Proof.
  split; intros (m & H); [exists m; intros m' Hm; apply H; lia |].
  exists (S m); intros [| m'] Hm; [lia |]; apply H; lia.
Qed.

Lemma evnf_ext f g x : (forall n, rnfo (f n) = rnfo (g n)) -> evnf f x -> evnf g x.
Proof. intros E (m & H); exists m; intros m' Hm; rewrite <- E; apply H, Hm. Qed.

(** Finitely many readings that each settle from some fuel on settle
    together. *)
Lemma ev_forall {X} (F : list X) (P : X -> nat -> Prop) :
  (forall x, In x F -> exists m, forall m', m <= m' -> P x m') ->
  exists m, forall m', m <= m' -> forall x, In x F -> P x m'.
Proof.
  induction F as [| y F IH]; intros H; [exists 0; intros _ _ x [] |].
  destruct (H y (or_introl eq_refl)) as (m1 & H1).
  destruct IH as (m2 & H2); [intros x Hx; apply H; right; exact Hx |].
  exists (Nat.max m1 m2); intros m' Hm x [<- | Hx]; [apply H1 | apply H2; [| exact Hx]]; lia.
Qed.

(** * Stuck compositions *)

(** The clauses at which a stuck composition over [a] reads its tube. *)
Notation stuck_clauses a := (nf (cshift (ccanon a))).

Lemma rsys_defined Cs f : (forall C, In C Cs -> clause_ok C = true -> f C <> None) ->
  exists T, rsys Cs f = Some T.
Proof.
  induction Cs as [| C Cs IH]; intros H; simpl; [eauto |].
  destruct IH as (T & ->); [intros C' HC; apply H; right; exact HC |].
  destruct (clause_ok C) eqn:Ok; [| eauto].
  destruct (f C) eqn:E; [eauto | exfalso; exact (H C (or_introl eq_refl) Ok E)].
Qed.

Lemma rstuck_some R R' A T bv xb : rnfo bv = Some xb ->
  (forall C, In C (stuck_clauses A) -> clause_ok C = true -> rnfo (T (face_mgu C)) <> None) ->
  exists x, rstuck R R' A T bv = RNf x.
Proof.
  intros Hb Hf; unfold rstuck, rcom_stuck; cbv zeta; rewrite Hb.
  destruct (rsys_defined _ _ Hf) as (T0 & ->); destruct (_ && _); eexists; reflexivity.
Qed.

Lemma bool_eqb_canon x u : x = ttrue \/ x = tfalse -> bool_eqb x u = true -> u = x.
Proof. intros [-> | ->]; destruct u; simpl; congruence. Qed.

(** A stuck composition reads a boolean only when its base and its
    tube at every clause that is not absurd read it. *)
Lemma rstuck_canon R R' A T bv x : x = ttrue \/ x = tfalse -> rstuck R R' A T bv = RNf x ->
  rnfo bv = Some x /\
  forall C, In C (stuck_clauses A) -> clause_ok C = true -> rnfo (T (face_mgu C)) = Some x.
Proof.
  intros Hx; unfold rstuck, rcom_stuck; cbv zeta.
  destruct (rnfo bv) as [bn |]; [| discriminate].
  destruct (_ && _) eqn:Eq; intros E.
  - injection E as <-; apply andb_true_iff in Eq as [_ Eq]; unfold sys_forall in Eq.
    rewrite forallb_forall in Eq.
    split; [reflexivity |]; intros C HC Ok; specialize (Eq C HC); rewrite Ok in Eq.
    destruct (rnfo (T (face_mgu C))) as [u |]; [| discriminate].
    rewrite (bool_eqb_canon _ _ Hx Eq); reflexivity.
  - destruct (rsys _ _); [| discriminate].
    injection E as E; destruct Hx; subst; discriminate.
Qed.

Lemma rstuck_canon_back R R' A T bv x : x = ttrue \/ x = tfalse -> rnfo bv = Some x ->
  (forall C, In C (stuck_clauses A) -> clause_ok C = true -> rnfo (T (face_mgu C)) = Some x) ->
  rstuck R R' A T bv = RNf x.
Proof.
  intros Hx Hb Hf; unfold rstuck; cbv zeta; rewrite Hb.
  replace (bool_eqb x x && _) with true; [reflexivity |].
  symmetry; apply andb_true_iff; split; [destruct Hx as [-> | ->]; reflexivity |].
  unfold sys_forall; apply forallb_forall; intros C HC.
  destruct (clause_ok C) eqn:Ok; [| reflexivity].
  rewrite (Hf C HC Ok); destruct Hx as [-> | ->]; reflexivity.
Qed.
