(** Kan composition at [bool] in C1c's evaluation, read at one stage:
    its unfolding at one fuel, its tube read at a later stage of the
    direction and the outer dimensions as the tube at that stage, up to
    one fuel, readings that settle from some fuel on, and a stuck
    composition, which depends only on the normal forms of its base and
    of its tube on the faces of its cofibration, and reads a boolean
    only when they all read it.

    Source: Written here, following C1b's NbeComNatural.v and
    VcomNatural.v (CartesianPaths), whose tube at a later stage and
    stuck composition at a canonical boolean this file restates for
    C1c's fuel and computations, and through them Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, p. 23 (the observation
    before Remark 4.18), for the faces.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeBoolLaws, CartesianPiSigma.NbeNeIf,
    CartesianPiSigma.EvalStage, CartesianPiSigma.EvalStageExt,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianPiSigma Require Export NbeBoolLaws.
From Loquat.CartesianPiSigma Require Import EvalStage EvalStageExt NbeNeIf.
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

Lemma com_stage_shift k D :
  seq (dcomp k (dup D)) (dscons (k 0) (dcomp (fun n => k (S n)) D)).
Proof.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_seq; intros j; reflexivity.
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
  intros i; rewrite (com_stage_shift k _ i); destruct i; [reflexivity |]; cbn [dscons].
  symmetry; apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

(** The tube at the stage [σ] and the direction [x], as the premise of
    [T_com] reads it. *)
Definition ctube (t : tm) (rho : cenv) (delta sigma : stage) (x : dim) : comp :=
  ceval t (cenv_shift sigma rho) (dscons x (dcomp sigma delta)).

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

(** [g] reads the normal form [x] from some fuel on; [cnf c σ x] is
    [evnf (fun m => c m σ) x]. *)
Definition evnf (g : nat -> rd) (x : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (g m') = Some x.

Lemma evnf_sandwich f g x : (forall n, rle (f n) (g n)) -> (forall n, rle (g n) (f (S n))) ->
  evnf f x <-> evnf g x.
Proof.
  intros H1 H2; split; intros (m & H).
  - exists m; intros m' Hm; apply (rnfo_le _ _ _ (H1 m')), H, Hm.
  - exists (S m); intros [| m'] Hm; [lia |]; apply (rnfo_le _ _ _ (H2 m')), H; lia.
Qed.

Lemma evnf_succ g x : evnf g x <-> evnf (fun n => g (S n)) x.
Proof.
  split; intros (m & H); [exists m; intros m' Hm; apply H; lia |].
  exists (S m); intros [| m'] Hm; [lia |]; apply H; lia.
Qed.

Lemma evnf_ext f g x : (forall n, rnfo (f n) = rnfo (g n)) -> evnf f x -> evnf g x.
Proof. intros E (m & H); exists m; intros m' Hm; rewrite <- E; apply H, Hm. Qed.

Lemma evnf_unique g x y : evnf g x -> evnf g y -> x = y.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E; rewrite (H' _ (Nat.le_max_r m m')) in E.
  congruence.
Qed.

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

Lemma rsys_ext_in F f g : (forall e, In e F -> f e = g e) -> rsys F f = rsys F g.
Proof.
  induction F as [| e F IH]; intros H; simpl; [reflexivity |].
  rewrite (H e (or_introl eq_refl)), IH; [reflexivity |]; intros e' He; apply H; right; exact He.
Qed.

Lemma rsys_defined F f : (forall e, In e F -> f e <> None) -> exists T, rsys F f = Some T.
Proof.
  induction F as [| e F IH]; intros H; simpl; [eauto |].
  destruct (f e) eqn:E; [| exfalso; exact (H e (or_introl eq_refl) E)].
  destruct IH as (T & ->); [intros e' He; apply H; right; exact He | eauto].
Qed.

(** A stuck composition depends only on the normal forms of its base
    and of its tube on the faces. *)
Lemma rstuck_ext R R' A T T' bv bv' : rnfo bv = rnfo bv' ->
  (forall e, In e (faces A) -> rnfo (T (dup (face_mgu e))) = rnfo (T' (dup (face_mgu e)))) ->
  rstuck R R' A T bv = rstuck R R' A T' bv'.
Proof.
  intros Hb Hf; unfold rstuck; cbv zeta; rewrite Hb, (rsys_ext_in _ _ _ Hf).
  destruct (rnfo bv') as [bn |]; [| reflexivity].
  destruct (rsys _ _); [| reflexivity].
  erewrite (forallb_in_ext _ _ (faces A)); [reflexivity |].
  intros e He; rewrite (Hf e He); reflexivity.
Qed.

Lemma rstuck_some R R' A T bv xb : rnfo bv = Some xb ->
  (forall e, In e (faces A) -> rnfo (T (dup (face_mgu e))) <> None) ->
  exists x, rstuck R R' A T bv = RNf x.
Proof.
  intros Hb Hf; unfold rstuck; cbv zeta; rewrite Hb.
  destruct (rsys_defined _ _ Hf) as (T0 & ->); destruct (_ && _); eexists; reflexivity.
Qed.

Lemma bool_eqb_canon x u : x = ttrue \/ x = tfalse -> bool_eqb x u = true -> u = x.
Proof. intros [-> | ->]; destruct u; simpl; congruence. Qed.

(** A stuck composition reads a boolean only when its base and its
    tube on every face read it. *)
Lemma rstuck_canon R R' A T bv x : x = ttrue \/ x = tfalse -> rstuck R R' A T bv = RNf x ->
  rnfo bv = Some x /\ forall e, In e (faces A) -> rnfo (T (dup (face_mgu e))) = Some x.
Proof.
  intros Hx; unfold rstuck; cbv zeta.
  destruct (rnfo bv) as [bn |]; [| discriminate].
  destruct (rsys _ _); [| discriminate].
  destruct (_ && _) eqn:Eq; intros E; [| injection E as E; destruct Hx; subst; discriminate].
  injection E as <-; apply andb_true_iff in Eq as [_ Eq]; rewrite forallb_forall in Eq.
  split; [reflexivity |]; intros e He; specialize (Eq e He).
  destruct (rnfo (T (dup (face_mgu e)))) as [u |]; [| discriminate].
  rewrite (bool_eqb_canon _ _ Hx Eq); reflexivity.
Qed.

Lemma rstuck_canon_back R R' A T bv x : x = ttrue \/ x = tfalse -> rnfo bv = Some x ->
  (forall e, In e (faces A) -> rnfo (T (dup (face_mgu e))) = Some x) ->
  rstuck R R' A T bv = RNf x.
Proof.
  intros Hx Hb Hf; unfold rstuck; cbv zeta; rewrite Hb.
  destruct (rsys_defined (faces A) (fun e => rnfo (T (dup (face_mgu e))))) as (T0 & ->);
    [intros e He; rewrite (Hf e He); discriminate |].
  replace (bool_eqb x x && _) with true; [reflexivity |].
  symmetry; apply andb_true_iff; split; [destruct Hx as [-> | ->]; reflexivity |].
  apply forallb_forall; intros e He; rewrite (Hf e He); destruct Hx as [-> | ->]; reflexivity.
Qed.
