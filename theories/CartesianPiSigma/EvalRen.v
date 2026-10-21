(** C1c's evaluation, application, path application, [if] and readback
    commute with renaming of the term variables of readings, up to the
    pointwise equality [req] of ReadingLaws.v; readback renames the
    normal form it returns. First, renaming commutes with reflection,
    the projections and C1b's stuck composition at [bool].

    Source: Written here, following C1b's EvalRen.v (CartesianPaths),
    whose statement this restates for C1c's closures and fuel, and Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §3.2 (p. 21). Renaming acts on
    the neutral terms a reading holds and on the values of its closures,
    not on the terms of closures, whose variables the closure's
    environment interprets; so the fuel is the same on both sides, and
    the proof is one induction on it, as Fuel.v's.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.ReadingLaws, CartesianPiSigma.SyntaxLaws,
    CartesianInterval.Faces, LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianPiSigma Require Export ReadingLaws.
From Loquat.CartesianPiSigma Require Import SyntaxLaws.

(** * Renaming of readings *)

Lemma rd_ren_reflect xi A rho delta e :
  rd_ren xi (rreflect A rho delta e) = rreflect A (renv xi rho) delta (tm_ren xi e).
Proof. destruct A; reflexivity. Qed.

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

Lemma rd_ren_fst xi a : rd_ren xi (vfst a) = vfst (rd_ren xi a).
Proof. destruct a; try reflexivity; destruct t; try reflexivity; apply rd_ren_reflect. Qed.

Lemma req_ren_snd xi a : req (rd_ren xi (vsnd a)) (vsnd (rd_ren xi a)).
Proof.
  destruct a; try apply req_refl; destruct t; try apply req_refl; simpl vsnd.
  apply req_ren_reflect; [| apply seq_refl].
  apply env_req_econs; [| apply env_req_refl].
  apply vreq_ren_reflect; [apply env_req_refl | apply seq_refl].
Qed.

Lemma rnfo_ren xi a : rnfo (rd_ren xi a) = option_map (tm_ren xi) (rnfo a).
Proof. destruct a; reflexivity. Qed.

(** ** Composition at [bool] *)

Lemma bool_eqb_ren xi c t : bool_eqb (tm_ren xi c) (tm_ren xi t) = bool_eqb c t.
Proof. destruct c; simpl; try reflexivity; destruct t; reflexivity. Qed.

Lemma rsys_ext F f g : (forall e, f e = g e) -> rsys F f = rsys F g.
Proof. intros H; induction F as [| e F IH]; simpl; [reflexivity | now rewrite H, IH]. Qed.

Lemma rsys_ren xi F f :
  rsys F (fun e => option_map (tm_ren xi) (f e)) = option_map (tm_ren xi) (rsys F f).
Proof.
  induction F as [| e F IH]; simpl; [reflexivity |].
  rewrite IH; destruct (f e), (rsys F f); reflexivity.
Qed.

Lemma req_ren_stuck xi r r' a t t' b b' :
  vreq (vren xi t) t' -> req (rd_ren xi b) b' ->
  req (rd_ren xi (rstuck r r' a t b)) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck; cbv zeta.
  rewrite <- (rnfo_req _ _ Hb), rnfo_ren.
  assert (Hf : forall e, rnfo (t' (dup (face_mgu e)))
                         = option_map (tm_ren xi) (rnfo (t (dup (face_mgu e)))))
    by (intros e; rewrite <- (rnfo_req _ _ (Ht _)); apply rnfo_ren).
  rewrite (rsys_ext _ (fun e => rnfo (t' (dup (face_mgu e)))) _ Hf), rsys_ren.
  destruct (rnfo b) as [bn |]; simpl; [| apply req_refl].
  destruct (rsys _ _) as [T |]; simpl; [| apply req_refl].
  rewrite bool_eqb_ren.
  rewrite (forallb_in_ext
    (fun e => match rnfo (t' (dup (face_mgu e))) with
              | Some n => bool_eqb (tm_ren xi bn) n | None => false end)
    (fun e => match rnfo (t (dup (face_mgu e))) with
              | Some n => bool_eqb bn n | None => false end));
    [| intros e _; rewrite Hf; destruct (rnfo _); simpl; [apply bool_eqb_ren | reflexivity]].
  destruct (_ && _); apply req_refl.
Qed.

(** * Commutation *)

Theorem eval_rd_ren n :
  (forall t xi rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi (eval n t rho delta)) (eval n t rho' delta')) /\
  (forall xi f f' a a', req (rd_ren xi f) f' -> vreq (vren xi a) a' ->
     req (rd_ren xi (vapp n f a)) (vapp n f' a')) /\
  (forall xi p p' r, req (rd_ren xi p) p' ->
     req (rd_ren xi (vpapp n p r)) (vpapp n p' r)) /\
  (forall xi C rho rho' delta delta' b b' w1 w1' w2 w2', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi b) b' -> vreq (vren xi w1) w1' ->
     vreq (vren xi w2) w2' ->
     req (rd_ren xi (vif n C rho delta b w1 w2)) (vif n C rho' delta' b' w1' w2')) /\
  (forall xi A rho rho' delta delta' v v', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi v) v' ->
     readback n A rho' delta' v' = option_map (tm_ren xi) (readback n A rho delta v)) /\
  (forall xi A rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     readback_ty n A rho' delta' = option_map (ty_ren xi) (readback_ty n A rho delta)).
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl in *; try apply req_refl; try reflexivity. }
  destruct IH as (Hev & Hap & Hpa & Hif & Hrb & Hrt).
  split; [| split; [| split; [| split; [| split]]]].
  - intros t xi rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u];
      intros sigma; unfold vren; simpl; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd.
    + exact (Hr k sigma).
    + apply req_refl.
    + apply req_refl.
    + apply Hif; [apply env_req_venv, Hr | exact Hsd | ..];
        intros s; apply (Hev _ xi _ _ _ _ Hr Hd).
    + apply req_lam; [apply env_req_venv, Hr | exact Hsd].
    + apply Hap; [apply (Hev _ xi _ _ _ _ Hr Hd) |].
      intros s; apply (Hev _ xi _ _ _ _ Hr Hd).
    + apply req_pair; apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite rd_ren_fst; apply req_fst, (Hev _ xi _ _ _ _ Hr Hd).
    + eapply req_trans; [apply req_ren_snd | apply req_snd, (Hev _ xi _ _ _ _ Hr Hd)].
    + apply req_path; intros r.
      apply (Hev _ xi _ _ _ _ (env_req_venv _ _ _ _ Hr) (dscons_seq _ _ _ Hsd)).
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, (Hev _ xi _ _ _ _ Hr Hd).
    + destruct A; [| apply (Hev _ xi _ _ _ _ Hr Hd) ..].
      rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
      assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      pose proof (env_req_venv _ dshift _ _ (env_req_venv _ sigma _ _ Hr)) as Hr'.
      destruct (dim_eqb _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
      destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr' Hu) |].
      apply req_ren_stuck; [intros s; apply (Hev _ xi _ _ _ _ Hr' Hu) |].
      apply (Hev _ xi _ _ _ _ Hr Hd).
    + apply req_refl.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply (Hev _ xi _ _ _ _ Hr Hd).
  - intros xi f f' a a' Hf Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | g |]; simpl in Hf |- *.
    + rewrite (req_nf_inv _ _ Hf); apply req_refl.
    + destruct (req_ne_inv _ _ _ _ _ Hf) as (rho' & delta' & -> & Hr & Hd).
      destruct A as [| A B | A B | A a0 a1]; simpl; try apply req_refl.
      rewrite (Hrb xi A rho rho' delta delta' a a' Hr Hd Ha).
      destruct (readback n A rho delta a); simpl; [| apply req_refl].
      apply req_ren_reflect; [apply env_req_econs; assumption | exact Hd].
    + destruct (req_lam_inv _ _ _ _ Hf) as (rho' & delta' & -> & Hr & Hd).
      exact (Hev t xi (econs a rho) (econs a' rho') delta delta'
               (env_req_econs _ _ _ _ _ Ha Hr) Hd dvar).
    + destruct (req_pair_inv _ _ _ Hf) as (b1 & b2 & -> & _ & _); apply req_refl.
    + destruct (req_path_inv _ _ Hf) as (g' & -> & _); apply req_refl.
    + rewrite (req_bot_inv _ Hf); apply req_refl.
  - intros xi p p' r Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | g |]; simpl in Hp |- *.
    + rewrite (req_nf_inv _ _ Hp); apply req_refl.
    + destruct (req_ne_inv _ _ _ _ _ Hp) as (rho' & delta' & -> & Hr & Hd).
      destruct A as [| A B | A B | A a0 a1]; simpl; try apply req_refl.
      destruct r; [apply (Hev _ xi _ _ _ _ Hr Hd) | apply (Hev _ xi _ _ _ _ Hr Hd) |].
      apply req_ren_reflect; [exact Hr | apply dscons_seq, Hd].
    + destruct (req_lam_inv _ _ _ _ Hp) as (rho' & delta' & -> & _ & _); apply req_refl.
    + destruct (req_pair_inv _ _ _ Hp) as (b1 & b2 & -> & _ & _); apply req_refl.
    + destruct (req_path_inv _ _ Hp) as (g' & -> & Hg); apply Hg.
    + rewrite (req_bot_inv _ Hp); apply req_refl.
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
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g |]; simpl in Hb0.
    + rewrite (req_nf_inv _ _ Hb0).
      destruct e; try exact (Hneu _); [apply (Hw1 dvar) | apply (Hw2 dvar)].
    + destruct (req_ne_inv _ _ _ _ _ Hb0) as (? & ? & E & _ & _); rewrite E; apply req_refl.
    + destruct (req_lam_inv _ _ _ _ Hb0) as (? & ? & E & _ & _); rewrite E; apply req_refl.
    + destruct (req_pair_inv _ _ _ Hb0) as (? & ? & E & _ & _); rewrite E; apply req_refl.
    + destruct (req_path_inv _ _ Hb0) as (? & E & _); rewrite E; apply req_refl.
    + rewrite (req_bot_inv _ Hb0); apply req_refl.
  - intros xi A rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1]; simpl.
    + rewrite <- (rnfo_req _ _ (Hv dvar)); apply rnfo_ren.
    + pose proof (env_req_up _ _ _ Hr) as Hr'.
      rewrite (Hrb (up_ren xi) B (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                 (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta'
                 (fun sigma => vapp n (rd_ren S (v sigma))
                                 (vshift sigma (vreflect A (renv S rho) delta (var 0))))
                 (fun sigma => vapp n (rd_ren S (v' sigma))
                                 (vshift sigma (vreflect A (renv S rho') delta' (var 0)))));
        [| apply env_req_econs; [apply vreq_ren_reflect |]; assumption | exact Hd |].
      * destruct (readback n B _ delta _); reflexivity.
      * intros s; apply Hap; [apply req_ren_up, Hv |].
        intros s'; apply (vreq_ren_reflect (up_ren xi) A _ _ _ _ (var 0) Hr' Hd).
    + assert (Hf : vreq (vren xi (fun s => vfst (v s))) (fun s => vfst (v' s)))
        by (intros s; unfold vren; rewrite rd_ren_fst; apply req_fst, Hv).
      rewrite (Hrb xi A rho rho' delta delta' _ _ Hr Hd Hf).
      rewrite (Hrb xi B (econs (fun s => vfst (v s)) rho) (econs (fun s => vfst (v' s)) rho')
                 delta delta' (fun s => vsnd (v s)) (fun s => vsnd (v' s)));
        [| apply env_req_econs; assumption | exact Hd |
         intros s; eapply req_trans; [apply req_ren_snd | apply req_snd, Hv]].
      destruct (readback n A _ _ _), (readback n B _ _ _); reflexivity.
    + rewrite (Hrb xi A (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta'))
                 (fun s => vpapp n (v (dcomp s dshift)) (s 0))
                 (fun s => vpapp n (v' (dcomp s dshift)) (s 0)));
        [| apply env_req_venv, Hr | exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)) | intros s; apply Hpa, Hv].
      destruct (readback n A _ _ _); reflexivity.
  - intros xi A rho rho' delta delta' Hr Hd; destruct A as [| A B | A B | A a0 a1]; simpl.
    + reflexivity.
    + rewrite (Hrt xi A rho rho' delta delta' Hr Hd).
      rewrite (Hrt (up_ren xi) B (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                 (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta');
        [| apply env_req_econs; [apply vreq_ren_reflect |]; try apply env_req_up; assumption
         | exact Hd].
      destruct (readback_ty n A _ _), (readback_ty n B _ _); reflexivity.
    + rewrite (Hrt xi A rho rho' delta delta' Hr Hd).
      rewrite (Hrt (up_ren xi) B (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                 (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta');
        [| apply env_req_econs; [apply vreq_ren_reflect |]; try apply env_req_up; assumption
         | exact Hd].
      destruct (readback_ty n A _ _), (readback_ty n B _ _); reflexivity.
    + rewrite (Hrt xi A (venv dshift rho) (venv dshift rho') _ _ (env_req_venv _ _ _ _ Hr)
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb xi A rho rho' (dscons d0 delta) (dscons d0 delta') (eval n a0 rho delta)
                 (eval n a0 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a0 xi _ _ _ _ Hr Hd)).
      rewrite (Hrb xi A rho rho' (dscons d1 delta) (dscons d1 delta') (eval n a1 rho delta)
                 (eval n a1 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a1 xi _ _ _ _ Hr Hd)).
      destruct (readback_ty n A _ _), (readback n A _ _ (eval n a0 _ _)),
        (readback n A _ _ (eval n a1 _ _)); reflexivity.
Qed.

Corollary eval_vren n t xi rho delta :
  vreq (vren xi (eval n t rho delta)) (eval n t (renv xi rho) delta).
Proof. apply (proj1 (eval_rd_ren n)); [apply env_req_refl | apply seq_refl]. Qed.

(** Readback of renamed values renames the normal form. *)
Corollary readback_vren n A xi rho delta v :
  readback n A (renv xi rho) delta (vren xi v) = option_map (tm_ren xi) (readback n A rho delta v).
Proof.
  apply (proj1 (proj2 (proj2 (proj2 (proj2 (eval_rd_ren n))))));
    [apply env_req_refl | apply seq_refl | intros sigma; apply req_refl].
Qed.

Corollary readback_ty_renv n A xi rho delta :
  readback_ty n A (renv xi rho) delta = option_map (ty_ren xi) (readback_ty n A rho delta).
Proof.
  apply (proj2 (proj2 (proj2 (proj2 (proj2 (eval_rd_ren n))))));
    [apply env_req_refl | apply seq_refl].
Qed.
