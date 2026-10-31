(** C2-Plain's evaluation, [unglue], [if] and readback commute with
    renaming of the term variables of readings, up to the pointwise
    equality [req] of ReadingLaws.v; readback renames the normal form
    it returns, and readback of an open term of an equivalence renames
    it past the binder of its argument.

    Source: Written here, following C2's RenLaws.v and EvalRen.v
    (CartesianGlue) for the fragment, with the cases of readback's
    systems of types and of open terms, and Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.2 (p. 21). Renaming acts on the neutral
    terms a reading holds and on the values of its environments, so the
    fuel is the same on both sides, and the proof is one induction on
    it, as Fuel.v's.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.StageLaws, CartesianGlue.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianGlue_Plain Require Export StageLaws.
From Loquat.CartesianGlue Require Import SyntaxLaws.

(** * Renaming of readings *)

Lemma rd_ren_reflect xi A rho delta e :
  rd_ren xi (rreflect A rho delta e) = rreflect A (renv xi rho) delta (tm_ren xi e).
Proof.
  induction A; try reflexivity; simpl; destruct (decide _ _); [apply IHA1 | reflexivity].
Qed.

Lemma env_req_venv xi tau rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv xi (venv tau rho)) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_req_econs xi v v' rho rho' :
  vreq (vren xi v) v' -> env_req (renv xi rho) rho' ->
  env_req (renv xi (econs v rho)) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

(** Past a binder, the renaming is lifted. *)
Lemma req_ren_up xi a b :
  req (rd_ren xi a) b -> req (rd_ren (up_ren xi) (rd_ren S a)) (rd_ren S b).
Proof.
  intros H; eapply req_trans; [apply rd_ren_comp |].
  eapply req_trans; [apply (rd_ren_ext _ (fun n => S (xi n))); reflexivity |].
  eapply req_trans; [apply req_sym, (rd_ren_comp S xi) |].
  apply req_ren, H.
Qed.

Lemma env_req_up xi rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv (up_ren xi) (renv S rho)) (renv S rho').
Proof. intros H k sigma; apply req_ren_up, H. Qed.

Lemma req_ren_reflect xi A rho rho' delta delta' e :
  env_req (renv xi rho) rho' -> seq delta delta' ->
  req (rd_ren xi (rreflect A rho delta e)) (rreflect A rho' delta' (tm_ren xi e)).
Proof. rewrite rd_ren_reflect; apply req_reflect. Qed.

Lemma vreq_ren_reflect xi A rho rho' delta delta' e :
  env_req (renv xi rho) rho' -> seq delta delta' ->
  vreq (vren xi (vreflect A rho delta e)) (vreflect A rho' delta' (tm_ren xi e)).
Proof.
  intros H Hd sigma; unfold vren, vreflect; rewrite tm_dsubst_ren.
  apply req_ren_reflect; [apply env_req_venv, H | exact (dcomp_seq _ _ _ _ (seq_refl _) Hd)].
Qed.

Lemma rd_ren_unglue xi a : rd_ren xi (vunglue a) = vunglue (rd_ren xi a).
Proof. destruct a; try reflexivity; destruct t; try reflexivity; apply rd_ren_reflect. Qed.

Lemma rnfo_ren xi a : rnfo (rd_ren xi a) = option_map (tm_ren xi) (rnfo a).
Proof. destruct a; reflexivity. Qed.

(** * Commutation *)

(** Renaming commutes with the systems readback writes at faces. *)
Lemma rbsys_ren_ext xi (rb rb' : eqn -> option tm) es :
  (forall e, option_map (tm_ren xi) (rb e) = rb' e) ->
  option_map (tm_ren xi) (rbsys rb es) = rbsys rb' es.
Proof.
  intros H; induction es as [| e es IH]; simpl; [reflexivity |].
  rewrite <- H, <- IH; destruct (rb e), (rbsys rb es); reflexivity.
Qed.

Lemma rbsys_ty_ren_ext xi (rb rb' : eqn -> option ty) es :
  (forall e, option_map (ty_ren xi) (rb e) = rb' e) ->
  option_map (ty_ren xi) (rbsys_ty rb es) = rbsys_ty rb' es.
Proof.
  intros H; induction es as [| e es IH]; simpl; [reflexivity |].
  rewrite <- H, <- IH; destruct (rb e), (rbsys_ty rb es); reflexivity.
Qed.

Theorem eval_rd_ren n :
  (forall t xi rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi (eval n t rho delta)) (eval n t rho' delta')) /\
  (forall xi a e rho rho' delta delta' g g', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi g) g' ->
     vreq (vren xi (vunglue_at n a e rho delta g)) (vunglue_at n a e rho' delta' g')) /\
  (forall xi C rho rho' delta delta' b b' w1 w1' w2 w2', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi b) b' -> vreq (vren xi w1) w1' ->
     vreq (vren xi w2) w2' ->
     req (rd_ren xi (vif n C rho delta b w1 w2)) (vif n C rho' delta' b' w1' w2')) /\
  (forall xi A rho rho' delta delta' v v', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi v) v' ->
     readback n A rho' delta' v' = option_map (tm_ren xi) (readback n A rho delta v)) /\
  (forall xi A B f rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     readback_open n A B f rho' delta'
     = option_map (tm_ren (up_ren xi)) (readback_open n A B f rho delta)) /\
  (forall xi A rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     readback_ty n A rho' delta' = option_map (ty_ren xi) (readback_ty n A rho delta)).
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl in *; try apply req_refl; try reflexivity;
      intros s; apply req_refl. }
  destruct IH as (Hev & Hun & Hif & Hrb & Hro & Hrt).
  split; [| split; [| split; [| split; [| split]]]].
  - intros t xi rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a e h];
      intros sigma; unfold vren; simpl; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd;
      try apply req_refl.
    + exact (Hr k sigma).
    + apply Hif; [apply env_req_venv, Hr | exact Hsd | ..];
        intros s; apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
      apply req_glue, (Hev _ xi _ _ _ _ Hr Hd).
    + exact (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ xi _ _ _ _ Hr Hd) sigma).
  - intros xi a e rho rho' delta delta' g g' Hr Hd Hg sigma; unfold vren; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| rewrite rd_ren_unglue; apply req_unglue, Hg].
    destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try apply req_refl.
    destruct t1; try apply req_refl.
    apply (Hev _ xi); [| exact (dcomp_seq _ _ _ _ (seq_refl sigma) Hd)].
    apply env_req_econs; [intros s; apply Hg | apply env_req_venv, Hr].
  - intros xi C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      req (rd_ren xi
            (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                   readback n C (econs vtrue rho) delta w1,
                   readback n C (econs vfalse rho) delta w2 with
             | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' e v1 v2)
             | _, _, _ => RBot end))
          (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                 readback n C (econs vtrue rho') delta' w1',
                 readback n C (econs vfalse rho') delta' w2' with
           | Some C', Some v1, Some v2 =>
               rreflect C (econs b' rho') delta' (tif C' (tm_ren xi e) v1 v2)
           | _, _, _ => RBot end)).
    { intros e.
      rewrite (Hrt (up_ren xi) C (econs vvar0 (renv S rho)) (econs vvar0 (renv S rho'))
                 delta delta');
        [| apply env_req_econs; [intros s; apply req_refl | apply env_req_up, Hr] | exact Hd].
      rewrite (Hrb xi C (econs vtrue rho) (econs vtrue rho') delta delta' w1 w1');
        [| apply env_req_econs; [intros s; apply req_refl | exact Hr] | exact Hd | exact Hw1].
      rewrite (Hrb xi C (econs vfalse rho) (econs vfalse rho') delta delta' w2 w2');
        [| apply env_req_econs; [intros s; apply req_refl | exact Hr] | exact Hd | exact Hw2].
      destruct (readback_ty n C _ delta), (readback n C _ delta w1),
        (readback n C _ delta w2); simpl; try apply req_refl.
      apply req_ren_reflect; [apply env_req_econs; assumption | exact Hd]. }
    pose proof (Hb dvar) as Hb0; unfold vren in Hb0.
    destruct (b dvar) as [e | A rho1 delta1 e | c |]; simpl in Hb0.
    + rewrite (req_nf_inv _ _ Hb0).
      destruct e; try exact (Hneu _); [apply (Hw1 dvar) | apply (Hw2 dvar)].
    + destruct (req_ne_inv _ _ _ _ _ Hb0) as (? & ? & E & _ & _); rewrite E; apply req_refl.
    + destruct (req_glue_inv _ _ Hb0) as (? & E & _); rewrite E; apply req_refl.
    + rewrite (req_bot_inv _ Hb0); apply req_refl.
  - intros xi A rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T e B]; simpl; try reflexivity.
    + rewrite <- (rnfo_req _ _ (Hv dvar)); apply rnfo_ren.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb xi B rho rho' delta delta' _ _ Hr Hd
                 (Hun _ _ _ _ _ _ _ _ _ Hr Hd Hv)).
      rewrite <- (rbsys_ren_ext xi
        (fun f => readback n T (venv (face_mgu f) rho) (dcomp (face_mgu f) delta)
                    (vshift (face_mgu f) v))).
      * destruct (rbsys _ _), (readback n B _ _ _); reflexivity.
      * intros f; symmetry; apply Hrb; [apply env_req_venv, Hr
          | apply dcomp_seq; [apply seq_refl | exact Hd] | intros s; apply Hv].
  - intros xi A B f rho rho' delta delta' Hr Hd; simpl.
    pose proof (env_req_up _ _ _ Hr) as Hr'.
    assert (Hx : env_req (renv (up_ren xi) (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho)))
                   (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
      by (apply env_req_econs; [exact (vreq_ren_reflect (up_ren xi) A _ _ _ _ (var 0) Hr' Hd)
                               | exact Hr']).
    apply (Hrb (up_ren xi)); [exact Hx | exact Hd |].
    exact (Hev f (up_ren xi) _ _ _ _ Hx Hd).
  - intros xi A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T e B]; simpl; try reflexivity.
    rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
    destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try reflexivity.
    destruct t1 as [| | | | f | | | | | | | | | | |]; try reflexivity.
    destruct t2 as [| | | | g | | | | | | | | | | |]; try reflexivity.
    assert (Hp : forall p, env_req (renv xi (venv (face_mgu p) rho)) (venv (face_mgu p) rho') /\
                   seq (dcomp (face_mgu p) delta) (dcomp (face_mgu p) delta'))
      by (intros p; split; [apply env_req_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]).
    rewrite (Hrt xi B rho rho' delta delta' Hr Hd).
    set (F := faces (csubst delta' a)).
    assert (ET : rbsys_ty (fun p => readback_ty n T (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')) F
                 = option_map (ty_ren xi)
                     (rbsys_ty (fun p => readback_ty n T (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)) F))
      by (symmetry; apply rbsys_ty_ren_ext; intros p; symmetry; apply Hrt; apply Hp).
    assert (EF : forall A0 B0 f0,
      rbsys (fun p => readback_open n A0 B0 f0 (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')) F
      = option_map (tm_ren (up_ren xi))
          (rbsys (fun p => readback_open n A0 B0 f0 (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)) F))
      by (intros A0 B0 f0; symmetry; apply rbsys_ren_ext; intros p; symmetry; apply Hro; apply Hp).
    rewrite ET, !EF.
    destruct (rbsys_ty (fun p => readback_ty n T (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)) F),
      (rbsys (fun p => readback_open n T B f (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)) F),
      (rbsys (fun p => readback_open n B T g (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)) F),
      (readback_ty n B rho delta); reflexivity.
Qed.

Corollary eval_vren n t xi rho delta :
  vreq (vren xi (eval n t rho delta)) (eval n t (renv xi rho) delta).
Proof. apply (proj1 (eval_rd_ren n)); [apply env_req_refl | apply seq_refl]. Qed.

(** Readback of renamed values renames the normal form. *)
Corollary readback_vren n A xi rho delta v :
  readback n A (renv xi rho) delta (vren xi v) = option_map (tm_ren xi) (readback n A rho delta v).
Proof.
  apply (proj1 (proj2 (proj2 (proj2 (eval_rd_ren n)))));
    [apply env_req_refl | apply seq_refl | intros sigma; apply req_refl].
Qed.

Corollary readback_ty_renv n A xi rho delta :
  readback_ty n A (renv xi rho) delta = option_map (ty_ren xi) (readback_ty n A rho delta).
Proof.
  apply (proj2 (proj2 (proj2 (proj2 (proj2 (eval_rd_ren n))))));
    [apply env_req_refl | apply seq_refl].
Qed.
