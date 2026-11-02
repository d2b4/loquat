(** C2's evaluation, [unglue], application, path application, [if] and
    readback at one fuel preserve the relations of StageLaws.v: values that read
    pointwise equal stages alike evaluate to such values, and read back
    alike; and the environment of a context reads equal stages alike.

    Source: Written here, following C1c's EvalStageExt.v
    (CartesianPiSigma), with the cases of Glue types, and C1b's
    EvalLaws.v (CartesianPaths), whose [eval_ext_all] the theorem
    [eval_vrel] extends to closures
    and fuel; C1b proves it by induction on terms, and here, since
    applying a closure evaluates its body, it is by induction on the
    fuel, for all the functions at once, as Fuel.v's monotonicity.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.StageLaws, CartesianGlue.Equivalences,
    CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianGlue Require Export StageLaws.
From Loquat.CartesianGlue Require Import Equivalences.

(** * Evaluation reads equal stages alike *)

Theorem eval_vrel n :
  (forall t rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     vrel (eval n t rho delta) (eval n t rho' delta')) /\
  (forall a rho rho' delta delta' wf wf' g g', erel rho rho' -> seq delta delta' ->
     vrel wf wf' -> vrel g g' ->
     vrel (vunglue_at n a rho delta wf g) (vunglue_at n a rho' delta' wf' g')) /\
  (forall f f' a a', rrel f f' -> vrel a a' -> rrel (vapp n f a) (vapp n f' a')) /\
  (forall p p' r, rrel p p' -> rrel (vpapp n p r) (vpapp n p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', erel rho rho' -> seq delta delta' ->
     vrel b b' -> vrel w1 w1' -> vrel w2 w2' ->
     rrel (vif n C rho delta b w1 w2) (vif n C rho' delta' b' w1' w2')) /\
  (forall A rho rho' delta delta' v v', erel rho rho' -> seq delta delta' -> vrel v v' ->
     readback n A rho delta v = readback n A rho' delta' v') /\
  (forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = readback_ty n A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl; try reflexivity; intros ? ? _; reflexivity. }
  destruct IH as (Hev & Hun & Hap & Hpa & Hif & Hrb & Hrt).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros t rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f g];
      intros sigma sigma' Hs; simpl; pose proof (dcomp_seq _ _ _ _ Hs Hd) as Hsd.
    + apply Hr, Hs.
    + reflexivity.
    + reflexivity.
    + apply Hif; [apply erel_venv; assumption | exact Hsd | ..];
        apply vrel_shift; [apply Hev; assumption | exact Hs | apply Hev; assumption
                          | exact Hs | apply Hev; assumption | exact Hs].
    + repeat split; [exact Hsd |]; apply erel_venv; assumption.
    + apply Hap; [apply Hev; assumption |].
      apply vrel_shift; [apply Hev; assumption | exact Hs].
    + split; apply Hev; assumption.
    + apply rrel_fst, Hev; assumption.
    + apply rrel_snd; [apply Hev; assumption |].
      apply vrel_shift; [intros s s' Hs'; apply rrel_fst, Hev; assumption | exact Hs].
    + intros x; apply Hev; [apply erel_venv; assumption | apply dscons_seq, Hsd | apply seq_refl].
    + rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ _ Hs); apply Hpa, Hev; assumption.
    + destruct A as [| | | | c T f B];
        [| apply Hev; assumption ..
         | rewrite (csubst_ext _ _ c (dup_ext _ _ Hsd)); destruct (decide _ _); apply Hev; assumption].
      rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
      assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma' delta')))
        by exact (dup_ext _ _ Hsd).
      assert (Hr' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma' rho')))
        by (apply erel_venv; [apply erel_venv; assumption | apply seq_refl]).
      destruct (dim_eqb _ _); [apply Hev; assumption |].
      destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
      apply rrel_stuck; [apply Hev; assumption | apply Hev; assumption].
    + reflexivity.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; try assumption; apply Hev; assumption.
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma sigma' Hs; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq _ _ _ _ Hs Hd)).
    destruct (decide _ _); [| apply rrel_unglue, Hg, Hs].
    apply Hap; [apply rrel_fst, Hwf, Hs | apply vrel_shift; assumption].
  - intros f f' a a' Hf Ha; destruct f; destruct f'; simpl in Hf; try contradiction;
      try discriminate; simpl; try reflexivity.
    + destruct Hf as (<- & Hd & <- & Hr); destruct t; simpl; try reflexivity.
      rewrite (Hrb _ _ _ _ _ _ _ Hr Hd Ha); destruct (readback n t1 r0 s0 a'); [| reflexivity].
      apply rrel_reflect; [apply erel_econs |]; assumption.
    + destruct Hf as (<- & Hd & Hr).
      apply Hev; [apply erel_econs; assumption | exact Hd | apply seq_refl].
  - intros p p' r Hp; destruct p; destruct p'; simpl in Hp; try contradiction;
      try discriminate; simpl; try reflexivity.
    + destruct Hp as (<- & Hd & <- & Hr); destruct t; simpl; try reflexivity.
      destruct r; [apply Hev; [exact Hr | exact Hd | apply seq_refl] .. |].
      apply rrel_reflect; [exact Hr | apply dscons_seq, Hd].
    + apply Hp.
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
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl.
    + apply rnfo_rrel, Hv, seq_refl.
    + assert (Hx : vrel (vreflect A (renv S rho) delta (var 0))
                     (vreflect A (renv S rho') delta' (var 0)))
        by (apply vrel_reflect; [apply erel_renv |]; assumption).
      erewrite (Hrb B _ _ _ _ _ _ (erel_econs _ _ _ _ Hx (erel_renv _ _ _ Hr)) Hd);
        [reflexivity |].
      intros s s' Hs; apply Hap; [apply rrel_ren, Hv, Hs | apply vrel_shift; assumption].
    + assert (Hf : vrel (fun s => vfst (v s)) (fun s => vfst (v' s)))
        by (intros s s' Hs; apply rrel_fst, Hv, Hs).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd Hf).
      erewrite (Hrb B _ _ _ _ _ _ (erel_econs _ _ _ _ Hf Hr) Hd); [reflexivity |].
      intros s s' Hs; apply rrel_snd; [apply Hv, Hs | apply vrel_shift; assumption].
    + erewrite (Hrb A _ _ _ _ _ _ (erel_venv _ _ _ _ Hr (seq_refl dshift))
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))); [reflexivity |].
      intros s s' Hs; rewrite (Hs 0); apply Hpa, Hv, dcomp_seq; [exact Hs | apply seq_refl].
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb B _ _ _ _ _ _ Hr Hd (Hun a _ _ _ _ _ _ _ _ Hr Hd (Hev f _ _ _ _ Hr Hd) Hv)).
      rewrite (rbsys_ext _ (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                      (vshift (face_mgu e) v'))); [reflexivity |].
      intros e; apply Hrb; [exact (erel_venv _ _ _ _ Hr (seq_refl _))
        | apply dcomp_seq; [apply seq_refl | exact Hd] | apply vrel_shift; [exact Hv | apply seq_refl]].
  - intros A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl.
    + reflexivity.
    + assert (Hx : erel (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                     (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
        by (apply erel_econs; [apply vrel_reflect; [apply erel_renv |] | apply erel_renv];
            assumption).
      rewrite (Hrt A _ _ _ _ Hr Hd), (Hrt B _ _ _ _ Hx Hd); reflexivity.
    + assert (Hx : erel (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                     (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
        by (apply erel_econs; [apply vrel_reflect; [apply erel_renv |] | apply erel_renv];
            assumption).
      rewrite (Hrt A _ _ _ _ Hr Hd), (Hrt B _ _ _ _ Hx Hd); reflexivity.
    + rewrite (Hrt A _ _ _ _ (erel_venv _ _ _ _ Hr (seq_refl dshift))
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d0 _ _ Hd) (Hev a0 _ _ _ _ Hr Hd)).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d1 _ _ Hd) (Hev a1 _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
      rewrite (Hrt B _ _ _ _ Hr Hd).
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Hr (seq_refl _)) as He.
      assert (Hs : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) delta'))
        by (intros e; apply dcomp_seq; [apply seq_refl | exact Hd]).
      rewrite (rbsys_ty_ext _ (fun e => readback_ty n T (venv (face_mgu e) rho')
                                         (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrt; [apply He | apply Hs]].
      rewrite (rbsys_ext _ (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
Qed.

(** The environment of a context reads equal stages alike. *)
Corollary env_erel Gamma : forall xi, erel (env Gamma xi) (env Gamma xi).
Proof.
  induction Gamma as [| A Gamma IH]; intros xi; simpl; [intros k; apply vrel_nf |].
  apply erel_econs; [apply vrel_reflect; [apply IH | apply seq_refl] | apply IH].
Qed.
