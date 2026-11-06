(** C4's evaluation, its composition at a decoding, [unglue],
    application, path application, [if], [s1ind], reflection, the
    projections, readback and readback of codes commute with renaming
    of the term variables of readings, up to the pointwise equality
    [req] of ReadingLaws.v; readback renames the normal form it
    returns.

    Source: Written here, following C3's EvalRen.v (CartesianCircle),
    with the cases of the universes, and through it C2's, C1c's and
    C1b's, and Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21).
    Renaming acts on the neutral terms a reading holds and on the values
    of its closures, not on the terms of closures, whose variables the
    closure's environment interprets; so the fuel is the same on both
    sides, and the proof is one induction on it, as Fuel.v's. C3's
    departures stay. Departure for the universes: reflection and the
    projections are by fuel and read codes by evaluation, so their
    commutation with renaming, C3's RenLaws.v's, joins the induction;
    a code renames as a closure, and a neutral code's decoding as the
    neutral ([unlift_ren]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.RenLaws, CartesianUniverses.SyntaxLaws, CartesianUniverses.Equivalences,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianUniverses Require Export RenLaws.
From Loquat.CartesianUniverses Require Import SyntaxLaws Equivalences.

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

(** From [req (rd_ren ξ a) b] with [a] of a given head, [b] has that
    head; rewrites [b] by it. *)
Ltac req_inv H :=
  let E := fresh "E" in
  first
    [ rewrite (req_nf_inv _ _ H)
    | destruct (req_ne_inv _ _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_lam_inv _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_pair_inv _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_path_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_glue_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_hcom_inv _ _ _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_code_inv _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | rewrite (req_bot_inv _ H) ].

(** Closes a goal whose two sides agree once [b]'s head is known. *)
Ltac req_same H := req_inv H; first [apply req_refl | reflexivity].

Theorem eval_rd_ren n :
  (forall t xi rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi (eval n t rho delta)) (eval n t rho' delta')) /\
  (forall xi ca ca' c rho rho' d d' r r' a T T' w w', req (rd_ren xi ca) ca' ->
     env_req (renv xi rho) rho' -> seq d d' -> vreq (vren xi T) T' -> vreq (vren xi w) w' ->
     req (rd_ren xi (vcom_el n ca c rho d r r' a T w)) (vcom_el n ca' c rho' d' r r' a T' w')) /\
  (forall xi a rho rho' delta delta' wf wf' g g', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi wf) wf' -> vreq (vren xi g) g' ->
     vreq (vren xi (vunglue_at n a rho delta wf g)) (vunglue_at n a rho' delta' wf' g')) /\
  (forall xi f f' a a', req (rd_ren xi f) f' -> vreq (vren xi a) a' ->
     req (rd_ren xi (vapp n f a)) (vapp n f' a')) /\
  (forall xi p p' r, req (rd_ren xi p) p' ->
     req (rd_ren xi (vpapp n p r)) (vpapp n p' r)) /\
  (forall xi C rho rho' delta delta' b b' w1 w1' w2 w2', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi b) b' -> vreq (vren xi w1) w1' ->
     vreq (vren xi w2) w2' ->
     req (rd_ren xi (vif n C rho delta b w1 w2)) (vif n C rho' delta' b' w1' w2')) /\
  (forall xi C rho rho' delta delta' wb wb' wl wl' x x', env_req (renv xi rho) rho' ->
     seq delta delta' -> vreq (vren xi wb) wb' -> vreq (vren xi wl) wl' ->
     vreq (vren xi x) x' ->
     req (rd_ren xi (vs1ind n C rho delta wb wl x)) (vs1ind n C rho' delta' wb' wl' x')) /\
  (forall xi A rho rho' delta delta' e, env_req (renv xi rho) rho' -> seq delta delta' ->
     req (rd_ren xi (reflect n A rho delta e)) (reflect n A rho' delta' (tm_ren xi e))) /\
  (forall xi a b, req (rd_ren xi a) b -> req (rd_ren xi (vfst n a)) (vfst n b)) /\
  (forall xi a b x y, req (rd_ren xi a) b -> vreq (vren xi x) y ->
     req (rd_ren xi (vsnd n a x)) (vsnd n b y)) /\
  (forall xi a b, req (rd_ren xi a) b -> req (rd_ren xi (vunglue n a)) (vunglue n b)) /\
  (forall xi A rho rho' delta delta' v v', env_req (renv xi rho) rho' -> seq delta delta' ->
     vreq (vren xi v) v' ->
     readback n A rho' delta' v' = option_map (tm_ren xi) (readback n A rho delta v)) /\
  (forall xi A rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     readback_ty n A rho' delta' = option_map (ty_ren xi) (readback_ty n A rho delta)) /\
  (forall xi l A rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
     readback_code n l A rho' delta' = option_map (tm_ren xi) (readback_code n l A rho delta)).
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl in *; try apply req_refl; try reflexivity;
      intros s; apply req_refl. }
  destruct IH as (Hev & Hce & Hun & Hap & Hpa & Hif & Hs1 & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  (* The variable [0] reflected at every stage, past a binder. *)
  assert (Hvr : forall xi A rho rho' delta delta', env_req (renv xi rho) rho' -> seq delta delta' ->
    vreq (vren (up_ren xi)
            (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0)))
         (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))).
  { intros xi A rho rho' delta delta' Hr Hd sigma; unfold vren.
    apply (Hre (up_ren xi) A _ _ _ _ (var 0));
      [apply env_req_venv, env_req_up, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]].
  - intros t xi rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                    | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                    | a];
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
    + apply Hfs, (Hev _ xi _ _ _ _ Hr Hd).
    + apply Hsn; [apply (Hev _ xi _ _ _ _ Hr Hd) |].
      intros s; apply Hfs, (Hev _ xi _ _ _ _ Hr Hd).
    + apply req_path; intros r.
      apply (Hev _ xi _ _ _ _ (env_req_venv _ _ _ _ Hr) (dscons_seq _ _ _ Hsd)).
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, (Hev _ xi _ _ _ _ Hr Hd).
    + assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      pose proof (env_req_venv _ dshift _ _ (env_req_venv _ sigma _ _ Hr)) as Hr'.
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
        destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr' Hu) |].
        apply req_ren_stuck; [intros s; apply (Hev _ xi _ _ _ _ Hr' Hu) |].
        apply (Hev _ xi _ _ _ _ Hr Hd).
      * apply (Hev _ xi _ _ _ _ Hr Hd).
      * apply (Hev _ xi _ _ _ _ Hr Hd).
      * apply (Hev _ xi _ _ _ _ Hr Hd).
      * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _); apply (Hev _ xi _ _ _ _ Hr Hd).
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
        destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr' Hu) |].
        apply req_hcom; intros s;
          [apply (Hev _ xi _ _ _ _ Hr' Hu) | apply (Hev _ xi _ _ _ _ Hr Hd)].
      * apply (Hev _ xi _ _ _ _ Hr Hd).
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
        destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr' Hu) |].
        apply Hce; [apply (Hev _ xi _ _ _ _ Hr' Hu) | apply env_req_venv, Hr | exact Hsd
                   | intros s; apply (Hev _ xi _ _ _ _ Hr' Hu)
                   | intros s; apply (Hev _ xi _ _ _ _ Hr Hd)].
    + apply req_refl.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); [apply (Hev _ xi _ _ _ _ Hr Hd) |].
      apply req_glue, (Hev _ xi _ _ _ _ Hr Hd).
    + exact (Hun _ _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ xi _ _ _ _ Hr Hd) (Hev _ xi _ _ _ _ Hr Hd) sigma).
    + apply req_refl.
    + rewrite (dsubst_ext _ _ r Hd); destruct (dsubst _ _); apply req_refl.
    + apply Hs1; [apply env_req_venv, Hr | exact Hsd | ..];
        intros s; apply (Hev _ xi _ _ _ _ Hr Hd).
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + apply req_code; [apply env_req_venv, Hr | exact Hsd].
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _);
        [apply (Hev _ xi _ _ _ _ Hr Hd) | apply req_code; [apply env_req_venv, Hr | exact Hsd]].
    + apply req_ren_lift, (Hev _ xi _ _ _ _ Hr Hd).
  - intros xi ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | | | | | | | A rho0 d0 |]; simpl in Hca |- *; try (req_same Hca).
    + rewrite (req_nf_inv _ _ Hca).
      rewrite (Hrb xi (TEl c) rho rho' (dscons r d) (dscons r d') w w' Hr (dscons_seq _ _ _ Hd) Hw).
      rewrite (rsys_ext _
        (fun e' => readback n (TEl c) (venv (dup (face_mgu e')) (venv dshift rho'))
                     (dcomp (dup (face_mgu e')) (dup d')) (vshift (dup (face_mgu e')) T'))
        (fun e' => option_map (tm_ren xi)
                     (readback n (TEl c) (venv (dup (face_mgu e')) (venv dshift rho))
                        (dcomp (dup (face_mgu e')) (dup d)) (vshift (dup (face_mgu e')) T))));
        [| intros e' _; apply Hrb;
           [apply env_req_venv, env_req_venv, Hr
           | apply dcomp_seq; [apply seq_refl | exact (dup_ext _ _ Hd)] | intros s; apply HT]].
      rewrite rsys_ren.
      destruct (rsys _ _) as [Ts |], (readback n (TEl c) rho _ w) as [b0 |]; simpl; try apply req_refl.
      rewrite unlift_ren.
      exact (Hre xi (TEl c) _ _ _ _ (com (TEl (unlift e)) r r' (disj (faces a)) Ts b0) Hr (dscons_seq _ _ _ Hd)).
    + destruct (req_code_inv _ _ _ _ Hca) as (rho0' & d0' & E & Hr0 & Hd0); rewrite E.
      rewrite (ty_dsubst_ext A _ _ Hd0).
      refine (Hev _ xi _ _ _ _ _ (seq_refl _) dvar).
      apply env_req_econs; [exact Hw |]; apply env_req_econs.
      * intros s; apply req_path; intros s'; apply HT.
      * intros k s; apply req_path; intros s'; apply (Hev _ xi _ _ _ _ Hr0 (seq_refl _)).
  - intros xi a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; unfold vren; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply Hug, Hg].
    apply Hap; [apply Hfs, Hwf | intros s; apply Hg].
  - intros xi f f' a a' Hf Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | g | b | r r' c t u | A rho delta |];
      simpl in Hf |- *; try (req_same Hf).
    + destruct (req_ne_inv _ _ _ _ _ Hf) as (rho' & delta' & -> & Hr & Hd).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try apply req_refl.
      rewrite (Hrb xi A rho rho' delta delta' a a' Hr Hd Ha).
      destruct (readback n A rho delta a); simpl; [| apply req_refl].
      apply Hre; [apply env_req_econs; assumption | exact Hd].
    + destruct (req_lam_inv _ _ _ _ Hf) as (rho' & delta' & -> & Hr & Hd).
      exact (Hev t xi (econs a rho) (econs a' rho') delta delta'
               (env_req_econs _ _ _ _ _ Ha Hr) Hd dvar).
  - intros xi p p' r Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | g | b | r' r'' c t u | A rho delta |];
      simpl in Hp |- *; try (req_same Hp).
    + destruct (req_ne_inv _ _ _ _ _ Hp) as (rho' & delta' & -> & Hr & Hd).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try apply req_refl.
      destruct r; [apply (Hev _ xi _ _ _ _ Hr Hd) | apply (Hev _ xi _ _ _ _ Hr Hd) |].
      apply Hre; [exact Hr | apply dscons_seq, Hd].
    + destruct (req_path_inv _ _ Hp) as (g' & -> & Hg); apply Hg.
  - intros xi C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      req (rd_ren xi
            (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                   readback n C (econs vtrue rho) delta w1,
                   readback n C (econs vfalse rho) delta w2 with
             | Some C', Some v1, Some v2 => reflect n C (econs b rho) delta (tif C' e v1 v2)
             | _, _, _ => RBot end))
          (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                 readback n C (econs vtrue rho') delta' w1',
                 readback n C (econs vfalse rho') delta' w2' with
           | Some C', Some v1, Some v2 =>
               reflect n C (econs b' rho') delta' (tif C' (tm_ren xi e) v1 v2)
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
      apply Hre; [apply env_req_econs; assumption | exact Hd]. }
    pose proof (Hb dvar) as Hb0; unfold vren in Hb0.
    destruct (b dvar) as [e | | | | | | | |]; simpl in Hb0; try (req_same Hb0).
    rewrite (req_nf_inv _ _ Hb0).
    destruct e; try exact (Hneu _); [apply (Hw1 dvar) | apply (Hw2 dvar)].
  - intros xi C rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    assert (Hneu : forall e,
      req (rd_ren xi
            (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                   readback n C (econs vbase rho) delta wb,
                   readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
                     (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
             | Some C', Some b', Some l' => reflect n C (econs x rho) delta (s1ind C' b' l' e)
             | _, _, _ => RBot end))
          (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                 readback n C (econs vbase rho') delta' wb',
                 readback n C (econs vloop0 (venv dshift rho'))
                   (dcomp dshift delta')
                   (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
           | Some C', Some b', Some l' =>
               reflect n C (econs x' rho') delta' (s1ind C' b' l' (tm_ren xi e))
           | _, _, _ => RBot end)).
    { intros e.
      rewrite (Hrt (up_ren xi) C (econs vvar0 (renv S rho)) (econs vvar0 (renv S rho'))
                 delta delta');
        [| apply env_req_econs; [intros s; apply req_refl | apply env_req_up, Hr] | exact Hd].
      rewrite (Hrb xi C (econs vbase rho) (econs vbase rho') delta delta' wb wb');
        [| apply env_req_econs; [intros s; apply req_refl | exact Hr] | exact Hd | exact Hwb].
      rewrite (Hrb xi C (econs vloop0 (venv dshift rho)) (econs vloop0 (venv dshift rho'))
                 (dcomp dshift delta) (dcomp dshift delta')
                 (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0))
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)));
        [| apply env_req_econs;
           [intros s; unfold vren, vloop0, rloop; destruct (s 0); apply req_refl
           | apply env_req_venv, Hr]
         | exact (dcomp_seq _ _ _ _ (seq_refl _) Hd)
         | intros s; apply Hpa, Hwl].
      destruct (readback_ty n C _ delta), (readback n C _ delta wb),
        (readback n C _ _ (fun sigma => vpapp n (wl _) _)); simpl; try apply req_refl.
      apply Hre; [apply env_req_econs; assumption | exact Hd]. }
    pose proof (Hx dvar) as Hx0; unfold vren in Hx0.
    destruct (x dvar) as [e | | | | | | r r' c t u | |]; simpl in Hx0.
    + rewrite (req_nf_inv _ _ Hx0).
      destruct e; try exact (Hneu _); [apply (Hwb dvar) |].
      destruct d; try exact (Hneu _); apply Hpa, (Hwl dvar).
    + req_same Hx0.
    + req_same Hx0.
    + req_same Hx0.
    + req_same Hx0.
    + req_same Hx0.
    + destruct (req_hcom_inv _ _ _ _ _ _ Hx0) as (t' & u' & E & Ht & Hu); rewrite E.
      rewrite (ty_dsubst_ext C _ _ Hd).
      refine (Hev _ xi _ _ _ _ _ (seq_refl _) dvar).
      repeat apply env_req_econs; try assumption.
      intros s; apply req_path; intros s'; apply Ht.
    + req_same Hx0.
    + req_same Hx0.
  - intros xi A rho rho' delta delta' e Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl.
    + apply req_refl.
    + apply req_ne; [exact Hr | exact Hd].
    + apply req_ne; [exact Hr | exact Hd].
    + apply req_ne; [exact Hr | exact Hd].
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
        [apply Hre; assumption | apply req_ne; [exact Hr | exact Hd]].
    + apply req_refl.
    + apply req_refl.
    + pose proof (Hev c xi rho rho' delta delta' Hr Hd dvar) as Hc; unfold vren in Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc;
        try (req_same Hc).
      destruct (req_code_inv _ _ _ _ Hc) as (rho0' & d0' & E & Hr0 & Hd0); rewrite E.
      apply Hre; assumption.
  - intros xi a b H; destruct a as [t | A rho delta e | | a1 a2 | | | | |];
      simpl in H |- *; try (req_same H).
    + destruct (req_ne_inv _ _ _ _ _ H) as (rho' & delta' & -> & Hr & Hd).
      destruct A; simpl; try apply req_refl; apply Hre; assumption.
    + destruct (req_pair_inv _ _ _ H) as (b1 & b2 & -> & H1 & _); exact H1.
  - intros xi a b x y H Hx; destruct a as [t | A rho delta e | | a1 a2 | | | | |];
      simpl in H |- *; try (req_same H).
    + destruct (req_ne_inv _ _ _ _ _ H) as (rho' & delta' & -> & Hr & Hd).
      destruct A; simpl; try apply req_refl; apply Hre; [apply env_req_econs |]; assumption.
    + destruct (req_pair_inv _ _ _ H) as (b1 & b2 & -> & _ & H2); exact H2.
  - intros xi a b H; destruct a as [t | A rho delta e | | | | a1 | | |];
      simpl in H |- *; try (req_same H).
    + destruct (req_ne_inv _ _ _ _ _ H) as (rho' & delta' & -> & Hr & Hd).
      destruct A as [| | | | c T f B | | |]; simpl; try apply req_refl.
      rewrite (csubst_ext _ _ c Hd); apply Hre; assumption.
    + destruct (req_glue_inv _ _ H) as (b1 & -> & H1); exact H1.
  - intros xi A rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl.
    + rewrite <- (rnfo_req _ _ (Hv dvar)); apply rnfo_ren.
    + rewrite (Hrb (up_ren xi) B
        (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
           (renv S rho))
        (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (renv S rho'))
        delta delta'
        (fun sigma => vapp n (rd_ren S (v sigma))
           (vshift sigma
              (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))))
        (fun sigma => vapp n (rd_ren S (v' sigma))
           (vshift sigma
              (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0)))));
        [| apply env_req_econs; [apply Hvr; assumption | apply env_req_up, Hr] | exact Hd |].
      * destruct (readback n B _ delta _); reflexivity.
      * intros s; apply Hap; [apply req_ren_up, Hv |].
        intros s'; apply (Hvr xi A rho rho' delta delta' Hr Hd).
    + assert (Hf : vreq (vren xi (fun s => vfst n (v s))) (fun s => vfst n (v' s)))
        by (intros s; apply Hfs, Hv).
      rewrite (Hrb xi A rho rho' delta delta' _ _ Hr Hd Hf).
      rewrite (Hrb xi B (econs (fun s => vfst n (v s)) rho) (econs (fun s => vfst n (v' s)) rho')
                 delta delta' (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s))))
                 (fun s => vsnd n (v' s) (vshift s (fun s => vfst n (v' s)))));
        [| apply env_req_econs; assumption | exact Hd |
         intros s; apply Hsn; [apply Hv | intros s'; apply Hf]].
      destruct (readback n A _ _ _), (readback n B _ _ _); reflexivity.
    + rewrite (Hrb xi A (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta'))
                 (fun s => vpapp n (v (dcomp s dshift)) (s 0))
                 (fun s => vpapp n (v' (dcomp s dshift)) (s 0)));
        [| apply env_req_venv, Hr | exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))
         | intros s; apply Hpa, Hv].
      destruct (readback n A _ _ _); reflexivity.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb xi B rho rho' delta delta' _ _ Hr Hd
                 (Hun _ _ _ _ _ _ _ _ _ _ Hr Hd (Hev f xi _ _ _ _ Hr Hd) Hv)).
      rewrite <- (rbsys_ren_ext xi
        (fun e => readback n T (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)
                    (vshift (face_mgu e) v))).
      * destruct (rbsys _ _), (readback n B _ _ _); reflexivity.
      * intros e; symmetry; apply Hrb;
          [apply env_req_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]
          | intros s; apply Hv].
    + pose proof (Hv dvar) as Hv0; unfold vren in Hv0.
      destruct (v dvar) as [t | | | | | | r r' c t u | |]; simpl in Hv0;
        try (req_same Hv0).
      destruct (req_hcom_inv _ _ _ _ _ _ Hv0) as (t' & u' & E & Ht & Hu); rewrite E.
      rewrite (Hrb xi TS1 rho rho' delta delta' u u' Hr Hd Hu).
      rewrite (rsys_ext _ _
        (fun e => option_map (tm_ren xi)
                    (readback n TS1 rho delta (vshift (dup (face_mgu e)) t))));
        [| intros e _; apply Hrb; [exact Hr | exact Hd | intros s; apply Ht]].
      rewrite rsys_ren.
      destruct (rsys _ _), (readback n TS1 rho delta u); reflexivity.
    + pose proof (Hv dvar) as Hv0; unfold vren in Hv0.
      destruct (v dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hv0; try (req_same Hv0);
        try (req_inv Hv0; cbn; rewrite pushlift_ren; reflexivity).
      destruct (req_code_inv _ _ _ _ Hv0) as (rho0' & d0' & E & Hr0 & Hd0); rewrite E.
      apply Hrc; assumption.
    + pose proof (Hev c xi rho rho' delta delta' Hr Hd dvar) as Hc; unfold vren in Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc.
      * rewrite (req_nf_inv _ _ Hc), <- (rnfo_req _ _ (Hv dvar)); apply rnfo_ren.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * destruct (req_code_inv _ _ _ _ Hc) as (rho0' & d0' & E & Hr0 & Hd0); rewrite E.
        apply Hrb; assumption.
      * req_same Hc.
  - intros xi A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl.
    + reflexivity.
    + rewrite (Hrt xi A rho rho' delta delta' Hr Hd).
      rewrite (Hrt (up_ren xi) B
        (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
           (renv S rho))
        (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (renv S rho')) delta delta');
        [| apply env_req_econs; [apply Hvr; assumption | apply env_req_up, Hr] | exact Hd].
      destruct (readback_ty n A _ _), (readback_ty n B _ _); reflexivity.
    + rewrite (Hrt xi A rho rho' delta delta' Hr Hd).
      rewrite (Hrt (up_ren xi) B
        (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
           (renv S rho))
        (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (renv S rho')) delta delta');
        [| apply env_req_econs; [apply Hvr; assumption | apply env_req_up, Hr] | exact Hd].
      destruct (readback_ty n A _ _), (readback_ty n B _ _); reflexivity.
    + rewrite (Hrt xi A (venv dshift rho) (venv dshift rho') _ _ (env_req_venv _ _ _ _ Hr)
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb xi A rho rho' (dscons d0 delta) (dscons d0 delta') (eval n a0 rho delta)
                 (eval n a0 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a0 xi _ _ _ _ Hr Hd)).
      rewrite (Hrb xi A rho rho' (dscons d1 delta) (dscons d1 delta') (eval n a1 rho delta)
                 (eval n a1 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a1 xi _ _ _ _ Hr Hd)).
      destruct (readback_ty n A _ _), (readback n A _ _ (eval n a0 _ _)),
        (readback n A _ _ (eval n a1 _ _)); reflexivity.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
      rewrite (Hrt xi B rho rho' delta delta' Hr Hd).
      assert (He : forall e, env_req (renv xi (venv (face_mgu e) rho)) (venv (face_mgu e) rho'))
        by (intros e; apply env_req_venv, Hr).
      assert (Hs : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) delta'))
        by (intros e; apply dcomp_seq; [apply seq_refl | exact Hd]).
      rewrite <- (rbsys_ty_ren_ext xi
        (fun e => readback_ty n T (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)));
        [| intros e; symmetry; apply Hrt; [apply He | apply Hs]].
      rewrite <- (rbsys_ren_ext xi
        (fun e => readback n (equiv T B) (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)
                    (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))));
        [| intros e; symmetry; apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]]].
      destruct (rbsys_ty _ _), (rbsys _ _), (readback_ty n B _ _); reflexivity.
    + reflexivity.
    + reflexivity.
    + pose proof (Hev c xi rho rho' delta delta' Hr Hd dvar) as Hc; unfold vren in Hc.
      destruct (eval n c rho delta dvar) as [e | | | | | | | A rho0 d0 |]; simpl in Hc.
      * rewrite (req_nf_inv _ _ Hc); simpl; rewrite unlift_ren; reflexivity.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * req_same Hc.
      * destruct (req_code_inv _ _ _ _ Hc) as (rho0' & d0' & E & Hr0 & Hd0); rewrite E.
        apply Hrt; assumption.
      * req_same Hc.
  - intros xi l A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c]; simpl.
    + reflexivity.
    + rewrite (Hrc xi l A rho rho' delta delta' Hr Hd).
      rewrite (Hrc (up_ren xi) l B
        (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
           (renv S rho))
        (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (renv S rho')) delta delta');
        [| apply env_req_econs; [apply Hvr; assumption | apply env_req_up, Hr] | exact Hd].
      destruct (readback_code n l A _ _), (readback_code n l B _ _); reflexivity.
    + rewrite (Hrc xi l A rho rho' delta delta' Hr Hd).
      rewrite (Hrc (up_ren xi) l B
        (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
           (renv S rho))
        (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (renv S rho')) delta delta');
        [| apply env_req_econs; [apply Hvr; assumption | apply env_req_up, Hr] | exact Hd].
      destruct (readback_code n l A _ _), (readback_code n l B _ _); reflexivity.
    + rewrite (Hrc xi l A (venv dshift rho) (venv dshift rho') _ _ (env_req_venv _ _ _ _ Hr)
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb xi A rho rho' (dscons d0 delta) (dscons d0 delta') (eval n a0 rho delta)
                 (eval n a0 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a0 xi _ _ _ _ Hr Hd)).
      rewrite (Hrb xi A rho rho' (dscons d1 delta) (dscons d1 delta') (eval n a1 rho delta)
                 (eval n a1 rho' delta') Hr (dscons_seq _ _ _ Hd) (Hev a1 xi _ _ _ _ Hr Hd)).
      destruct (readback_code n l A _ _), (readback n A _ _ (eval n a0 _ _)),
        (readback n A _ _ (eval n a1 _ _)); reflexivity.
    + rewrite (csubst_ext _ _ c Hd); destruct (decide _ _); [apply Hrc; assumption |].
      rewrite (Hrc xi l B rho rho' delta delta' Hr Hd).
      assert (He : forall e, env_req (renv xi (venv (face_mgu e) rho)) (venv (face_mgu e) rho'))
        by (intros e; apply env_req_venv, Hr).
      assert (Hs : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) delta'))
        by (intros e; apply dcomp_seq; [apply seq_refl | exact Hd]).
      rewrite <- (rbsys_ren_ext xi
        (fun e => readback_code n l T (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))
        (fun e => readback_code _ _ _ _ _));
        [| intros e; symmetry; apply Hrc; [apply He | apply Hs]].
      rewrite <- (rbsys_ren_ext xi
        (fun e => readback n (equiv T B) (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)
                    (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)))
        (fun e => readback _ _ _ _ _));
        [| intros e; symmetry; apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]]].
      destruct (rbsys (fun e => readback_code _ _ _ _ _) _), (rbsys (fun e => readback _ _ _ _ _) _), (readback_code n l B _ _); reflexivity.
    + reflexivity.
    + reflexivity.
    + apply Hrb; [exact Hr | exact Hd | apply (Hev c xi _ _ _ _ Hr Hd)].
Qed.

(** * Components

    The components of [eval_rd_ren] at one environment, renamed. *)

Corollary eval_vren n t xi rho delta :
  vreq (vren xi (eval n t rho delta)) (eval n t (renv xi rho) delta).
Proof. apply (proj1 (eval_rd_ren n)); [apply env_req_refl | apply seq_refl]. Qed.

Corollary reflect_ren n A xi rho delta e :
  req (rd_ren xi (reflect n A rho delta e)) (reflect n A (renv xi rho) delta (tm_ren xi e)).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & H & _);
    apply H; [apply env_req_refl | apply seq_refl].
Qed.

Corollary vreflect_ren n A xi rho delta e :
  vreq (vren xi (vreflect n A rho delta e)) (vreflect n A (renv xi rho) delta (tm_ren xi e)).
Proof.
  intros sigma; unfold vren, vreflect; rewrite tm_dsubst_ren.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & H & _);
    apply H; [intros k s; apply req_refl | apply seq_refl].
Qed.

Corollary fst_ren n xi a : req (rd_ren xi (vfst n a)) (vfst n (rd_ren xi a)).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H, req_refl.
Qed.

Corollary snd_ren n xi a x : req (rd_ren xi (vsnd n a x)) (vsnd n (rd_ren xi a) (vren xi x)).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _);
    apply H; [apply req_refl | intros s; apply req_refl].
Qed.

Corollary unglue_ren n xi a : req (rd_ren xi (vunglue n a)) (vunglue n (rd_ren xi a)).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H, req_refl.
Qed.

(** Readback of renamed values renames the normal form. *)
Corollary readback_vren n A xi rho delta v :
  readback n A (renv xi rho) delta (vren xi v) = option_map (tm_ren xi) (readback n A rho delta v).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _);
    apply H; [apply env_req_refl | apply seq_refl | intros sigma; apply req_refl].
Qed.

Corollary readback_ty_renv n A xi rho delta :
  readback_ty n A (renv xi rho) delta = option_map (ty_ren xi) (readback_ty n A rho delta).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _);
    apply H; [apply env_req_refl | apply seq_refl].
Qed.

Corollary readback_code_renv n l A xi rho delta :
  readback_code n l A (renv xi rho) delta
  = option_map (tm_ren xi) (readback_code n l A rho delta).
Proof.
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H);
    apply H; [apply env_req_refl | apply seq_refl].
Qed.
