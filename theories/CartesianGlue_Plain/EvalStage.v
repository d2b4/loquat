(** C2-Plain's evaluation and readback read pointwise equal stages
    alike, and evaluation is natural in the stage: a value of a term
    read at a later stage is the term evaluated there.

    Source: Written here, following C2's EvalStageExt.v and EvalStage.v
    (CartesianGlue) for the fragment, with readback's systems of types
    and the open terms of an equivalence.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.StageLaws, CartesianGlue.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianGlue_Plain Require Export StageLaws.
From Loquat.CartesianGlue Require Import SyntaxLaws.

(** * Systems *)

Lemma rbsys_ext (rb rb' : eqn -> option tm) es :
  (forall e, rb e = rb' e) -> rbsys rb es = rbsys rb' es.
Proof. intros H; induction es as [| e es IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

Lemma rbsys_ty_ext (rb rb' : eqn -> option ty) es :
  (forall e, rb e = rb' e) -> rbsys_ty rb es = rbsys_ty rb' es.
Proof. intros H; induction es as [| e es IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

(** * Evaluation reads equal stages alike *)

Theorem eval_vrel n :
  (forall t rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     vrel (eval n t rho delta) (eval n t rho' delta')) /\
  (forall a e rho rho' delta delta' g g', erel rho rho' -> seq delta delta' ->
     vrel g g' -> vrel (vunglue_at n a e rho delta g) (vunglue_at n a e rho' delta' g')) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', erel rho rho' -> seq delta delta' ->
     vrel b b' -> vrel w1 w1' -> vrel w2 w2' ->
     rrel (vif n C rho delta b w1 w2) (vif n C rho' delta' b' w1' w2')) /\
  (forall A rho rho' delta delta' v v', erel rho rho' -> seq delta delta' -> vrel v v' ->
     readback n A rho delta v = readback n A rho' delta' v') /\
  (forall A B f rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     readback_open n A B f rho delta = readback_open n A B f rho' delta') /\
  (forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = readback_ty n A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl; try reflexivity; intros ? ? _; reflexivity. }
  destruct IH as (Hev & Hun & Hif & Hrb & Hro & Hrt).
  split; [| split; [| split; [| split; [| split]]]].
  - intros t rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f g];
      intros sigma sigma' Hs; simpl; pose proof (dcomp_seq _ _ _ _ Hs Hd) as Hsd;
      try reflexivity.
    + apply Hr, Hs.
    + apply Hif; [apply erel_venv; assumption | exact Hsd | ..];
        apply vrel_shift; [apply Hev; assumption | exact Hs | apply Hev; assumption
                          | exact Hs | apply Hev; assumption | exact Hs].
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; try assumption; apply Hev; assumption.
  - intros a e rho rho' delta delta' g g' Hr Hd Hg sigma sigma' Hs; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq _ _ _ _ Hs Hd)).
    destruct (decide _ _); [| apply rrel_unglue, Hg, Hs].
    destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try reflexivity.
    destruct t1; try reflexivity.
    apply Hev; [apply erel_econs; [apply vrel_shift | apply erel_venv]; assumption
               | apply dcomp_seq; assumption | apply seq_refl].
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      rrel (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                  readback n C (econs vtrue rho) delta w1,
                  readback n C (econs vfalse rho) delta w2 with
            | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' e v1 v2)
            | _, _, _ => RBot end)
           (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                  readback n C (econs vtrue rho') delta' w1',
                  readback n C (econs vfalse rho') delta' w2' with
            | Some C', Some v1, Some v2 => rreflect C (econs b' rho') delta' (tif C' e v1 v2)
            | _, _, _ => RBot end)).
    { intros e.
      rewrite (Hrt C _ _ _ _ (erel_econs vvar0 vvar0 _ _ (vrel_nf _) (erel_renv _ _ _ Hr)) Hd).
      rewrite (Hrb C _ _ _ _ _ _ (erel_econs vtrue vtrue _ _ (vrel_nf _) Hr) Hd Hw1).
      rewrite (Hrb C _ _ _ _ _ _ (erel_econs vfalse vfalse _ _ (vrel_nf _) Hr) Hd Hw2).
      destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
        (readback n C (econs vtrue rho') delta' w1'),
        (readback n C (econs vfalse rho') delta' w2'); try reflexivity.
      apply rrel_reflect; [apply erel_econs |]; assumption. }
    pose proof (Hb dvar dvar (seq_refl _)) as Hb0.
    destruct (b dvar); destruct (b' dvar); simpl in Hb0; try contradiction; try discriminate;
      try reflexivity.
    injection Hb0 as ->; destruct t; try exact (Hneu _);
      [apply Hw1, seq_refl | apply Hw2, seq_refl].
  - intros A rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl; try reflexivity.
    + apply rnfo_rrel, Hv, seq_refl.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb B _ _ _ _ _ _ Hr Hd (Hun a _ _ _ _ _ _ _ Hr Hd Hv)).
      rewrite (rbsys_ext _ (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                      (vshift (face_mgu e) v'))); [reflexivity |].
      intros e; apply Hrb; [exact (erel_venv _ _ _ _ Hr (seq_refl _))
        | apply dcomp_seq; [apply seq_refl | exact Hd] | apply vrel_shift; [exact Hv | apply seq_refl]].
  - intros A B f rho rho' delta delta' Hr Hd; simpl.
    assert (Hx : erel (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                   (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
      by (apply erel_econs; [apply vrel_reflect; [apply erel_renv |] | apply erel_renv];
          assumption).
    apply Hrb; [exact Hx | exact Hd | apply Hev; assumption].
  - intros A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl; try reflexivity.
    rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
    destruct f as [| | | | | | f1 f2 | | | | | | | | |]; try reflexivity.
    destruct f1; try reflexivity; destruct f2; try reflexivity.
    assert (Hf : forall p, erel (venv (face_mgu p) rho) (venv (face_mgu p) rho') /\
                   seq (dcomp (face_mgu p) delta) (dcomp (face_mgu p) delta'))
      by (intros p; split; [apply erel_venv; [exact Hr | apply seq_refl]
                           | apply dcomp_seq; [apply seq_refl | exact Hd]]).
    rewrite (rbsys_ty_ext _ _ _ (fun p => Hrt _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p)))).
    rewrite (rbsys_ext _ _ _ (fun p => Hro _ _ _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p)))).
    rewrite (rbsys_ext _ _ _ (fun p => Hro _ _ _ _ _ _ _ (proj1 (Hf p)) (proj2 (Hf p)))).
    rewrite (Hrt B _ _ _ _ Hr Hd); reflexivity.
Qed.

(** The environment of a context reads equal stages alike. *)
Corollary env_erel Gamma : forall xi, erel (env Gamma xi) (env Gamma xi).
Proof.
  induction Gamma as [| A Gamma IH]; intros xi; simpl; [intros k; apply vrel_nf |].
  apply erel_econs; [apply vrel_reflect; [apply IH | apply seq_refl] | apply IH].
Qed.

(** * Naturality *)

Lemma erel_venv_comp rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  erel (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof. intros H Hs k s s' Hk; apply H, seq_dcomp_assoc; assumption. Qed.

Lemma vrel_shift_nat w w' sigma sigma' tau :
  vrel w w -> vrel (vshift tau w) w' -> seq sigma sigma' ->
  vrel (vshift (dcomp sigma tau) w) (vshift sigma' w').
Proof.
  intros W H Hs k k' Hk; unfold vshift.
  apply rrel_trans with (w (dcomp (dcomp k sigma) tau)).
  - apply W, seq_dcomp_assoc; apply seq_refl.
  - apply H, dcomp_seq; assumption.
Qed.

Theorem eval_nat n : forall t rho delta tau, erel rho rho ->
  vrel (vshift tau (eval n t rho delta)) (eval n t (venv tau rho) (dcomp tau delta)).
Proof.
  induction n as [| n IH]; intros t rho delta tau Hr; [intros ? ? _; reflexivity |].
  destruct (eval_vrel n) as (Hev & _ & Hif & _).
  assert (He : forall u, vrel (eval n u rho delta) (eval n u rho delta))
    by (intros u; apply Hev; [exact Hr | apply seq_refl]).
  destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a e h];
    intros sigma sigma' Hs; unfold vshift; simpl;
    pose proof (erel_venv_comp _ _ _ tau Hr Hs) as Hc;
    assert (Hd : seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)))
      by (apply seq_sym, seq_dcomp_assoc; [apply seq_sym, Hs | apply seq_refl]);
    pose proof (fun u => vrel_shift_nat _ _ _ _ _ (He u) (IH u rho delta tau Hr) Hs) as Hsh;
    try reflexivity.
  - apply Hr, dcomp_seq; [exact Hs | apply seq_refl].
  - apply Hif; [exact Hc | exact Hd | apply Hsh ..].
  - rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
      [exact (IH t rho delta tau Hr sigma sigma' Hs) |
       exact (IH u rho delta tau Hr sigma sigma' Hs)].
  - rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
      [exact (IH t rho delta tau Hr sigma sigma' Hs) |
       exact (IH b rho delta tau Hr sigma sigma' Hs)].
  - destruct n as [| m]; [reflexivity |]; simpl.
    destruct (eval_vrel m) as (Hev' & _).
    rewrite (csubst_ext _ _ a Hd); destruct (decide _ _).
    + destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try reflexivity.
      destruct t1; try reflexivity.
      apply Hev'; [apply erel_econs; [exact (Hsh h) | exact Hc] | exact Hd | apply seq_refl].
    + apply rrel_unglue; exact (IH h rho delta tau Hr sigma sigma' Hs).
Qed.

(** A value read at the stage [σ] is the term evaluated at [σ]. *)
Corollary eval_stage n t rho delta sigma :
  erel rho rho ->
  rrel (eval n t rho delta sigma) (eval n t (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros Hr; apply rrel_trans with (eval n t rho delta (dcomp dvar sigma)).
  - apply (proj1 (eval_vrel n)); [exact Hr | apply seq_refl |].
    intros i; unfold dcomp; symmetry; apply dsubst_id.
  - exact (eval_nat n t rho delta sigma Hr dvar dvar (seq_refl _)).
Qed.
