(** Monotonicity of C5's evaluation, its compositions at a decoding,
    a sum and an identity type, [natrec], [emptyrec], [sumrec], [idJ],
    [unglue], application, [if], [s1ind], reflection, the projections,
    readback and readback of codes in the fuel and in the environment,
    with stages equal pointwise.

    Source: Written here, following C4's Fuel.v (CartesianUniverses),
    with the cases of C5's new types and eliminators. Departure for C5:
    a composition at a sum or an identity type tests the heads of its
    branches, so where a head shows above but not below, the branch was
    out of fuel below and the composition's stuck reading is [RBot]
    (FuelOrder.v's [clauses_forall_gap]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import SyntaxLaws.
From Loquat.CartesianTarget Require Export FuelOrder Evaluation.

(** * Monotonicity *)

Lemma rbsys_mono (rb rb' : list eqn -> option tm) es s :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys rb es = Some s -> rbsys rb' es = Some s.
Proof.
  intros H; revert s; induction es as [| e es IH]; intros s E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

Lemma rbsys_ty_mono (rb rb' : list eqn -> option ty) es S' :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys_ty rb es = Some S' ->
  rbsys_ty rb' es = Some S'.
Proof.
  intros H; revert S'; induction es as [| e es IH]; intros S' E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys_ty rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

(** Closes an [rle] goal between equal readings. *)
Ltac rle_ok := first [reflexivity | apply rle_refl | exact I].

(** The cases of a reading whose head the other reading must share. *)
Ltac rle_other b := try (destruct b; try contradiction; rle_ok; fail).
Ltac rb_other b E := try (destruct b; try contradiction; exact E; fail).

(** At a reading out of fuel, readback at a sum or an identity type
    finds nothing. *)
Lemma readback_sum_bot n A B rho delta v :
  v dvar = RBot -> readback n (TSum A B) rho delta v = None.
Proof. destruct n; simpl; [reflexivity | intros ->; reflexivity]. Qed.

Lemma readback_id_bot n A a0 a1 rho delta v :
  v dvar = RBot -> readback n (TId A a0 a1) rho delta v = None.
Proof. destruct n; simpl; [reflexivity | intros ->; reflexivity]. Qed.

Theorem fuel_mono n : forall m, n <= m ->
  (forall t rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
     vle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall ca ca' c rho rho' d d' r r' a T T' w w', rle ca ca' -> env_le rho rho' ->
     seq d d' -> vle T T' -> vle w w' ->
     rle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w')) /\
  (forall A B rho rho' d d' r r' a T T' w w', env_le rho rho' -> seq d d' -> vle T T' -> vle w w' ->
     rle (vcom_sum n A B rho d r r' a T w) (vcom_sum m A B rho' d' r r' a T' w')) /\
  (forall A a0 a1 rho rho' d d' r r' a T T' w w', env_le rho rho' -> seq d d' -> vle T T' ->
     vle w w' ->
     rle (vcom_id n A a0 a1 rho d r r' a T w) (vcom_id m A a0 a1 rho' d' r r' a T' w')) /\
  (forall C s rho rho' delta delta' wz wz' x x', env_le rho rho' -> seq delta delta' ->
     vle wz wz' -> vle x x' ->
     rle (vnatrec n C s rho delta wz x) (vnatrec m C s rho' delta' wz' x')) /\
  (forall C rho rho' delta delta' x x', env_le rho rho' -> seq delta delta' -> vle x x' ->
     rle (vemptyrec n C rho delta x) (vemptyrec m C rho' delta' x')) /\
  (forall C l r rho rho' delta delta' x x', env_le rho rho' -> seq delta delta' -> vle x x' ->
     rle (vsumrec n C l r rho delta x) (vsumrec m C l r rho' delta' x')) /\
  (forall A C c rho rho' delta delta' x x', env_le rho rho' -> seq delta delta' -> vle x x' ->
     rle (vidJ n A C c rho delta x) (vidJ m A C c rho' delta' x')) /\
  (forall a rho rho' delta delta' wf wf' g g', env_le rho rho' -> seq delta delta' ->
     vle wf wf' -> vle g g' ->
     vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g')) /\
  (forall f f' a a', rle f f' -> vle a a' -> rle (vapp n f a) (vapp m f' a')) /\
  (forall p p' r, rle p p' -> rle (vpapp n p r) (vpapp m p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', env_le rho rho' ->
     seq delta delta' -> vle b b' -> vle w1 w1' -> vle w2 w2' ->
     rle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2')) /\
  (forall C rho rho' delta delta' wb wb' wl wl' x x', env_le rho rho' ->
     seq delta delta' -> vle wb wb' -> vle wl wl' -> vle x x' ->
     rle (vs1ind n C rho delta wb wl x) (vs1ind m C rho' delta' wb' wl' x')) /\
  (forall A rho rho' delta delta' e, env_le rho rho' -> seq delta delta' ->
     rle (reflect n A rho delta e) (reflect m A rho' delta' e)) /\
  (forall a b, rle a b -> rle (vfst n a) (vfst m b)) /\
  (forall a b x y, rle a b -> vle x y -> rle (vsnd n a x) (vsnd m b y)) /\
  (forall a b, rle a b -> rle (vunglue n a) (vunglue m b)) /\
  (forall A rho rho' delta delta' v v' x, env_le rho rho' -> seq delta delta' ->
     vle v v' ->
     readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x) /\
  (forall A rho rho' delta delta' X, env_le rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X) /\
  (forall l A rho rho' delta delta' x, env_le rho rho' -> seq delta delta' ->
     readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x).
Proof.
  induction n as [| n IH]; intros m Hm.
  { repeat split; intros; simpl in *; try discriminate; try exact I; intros s; exact I. }

  destruct m as [| m]; [lia |].
  destruct (IH m ltac:(lia))
    as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & Hun & Hap & Hpa & Hif & Hs1 & Hre & Hfs
        & Hsn & Hug & Hrb & Hrt & Hrc).
  (* The variable [0] reflected at every stage. *)
  assert (Hvr : forall A rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
    vle (fun sigma => reflect n A (venv sigma rho) (dcomp sigma delta) (var 0))
        (fun sigma => reflect m A (venv sigma rho') (dcomp sigma delta') (var 0))).
  { intros A rho rho' delta delta' Hr Hd sigma; apply Hre;
      [apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]. }
  repeat split.
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                  | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                  | a | | t | C z s t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                  | a b | a a0 a1];
    simpl; intros sigma; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd.
    + apply Hr.
    + rle_ok.
    + rle_ok.
    + apply Hif; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + simpl; repeat split; [exact Hsd | apply env_le_venv, Hr].
    + apply Hap; [apply Hev; assumption | apply vle_shift, Hev; assumption].
    + split; apply Hev; assumption.
    + apply Hfs, Hev; assumption.
    + apply Hsn; [apply Hev; assumption |].
      apply vle_shift; intros s; apply Hfs, Hev; assumption.
    + intros r; apply Hev; [apply env_le_venv, Hr | apply dscons_seq, Hsd].
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, Hev; assumption.
    + assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      assert (Hrt' : env_le (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho')))
        by (apply env_le_venv, env_le_venv, Hr).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rle_stuck; apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _); apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        simpl; repeat split; intros s; apply Hev; assumption.
      * apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply Hce; [apply Hev; assumption | apply env_le_venv, Hr | exact Hsd
                   | apply Hev; assumption | apply vle_shift, Hev; assumption].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rle_stuck_nat; apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rle_stuck_empty; apply Hev; assumption.
      * rle_ok.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply Hcs; [apply env_le_venv, Hr | exact Hsd | apply Hev; assumption
                   | apply vle_shift, Hev; assumption].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply Hci; [apply env_le_venv, Hr | exact Hsd | apply Hev; assumption
                   | apply vle_shift, Hev; assumption].
    + rle_ok.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; [assumption | assumption | apply Hev; assumption | apply Hev; assumption].
    + rle_ok.
    + rewrite (dsubst_ext _ _ r Hd); rle_ok.
    + apply Hs1; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _);
        [apply Hev; assumption | apply vle_code; assumption].
    + apply rle_lift, Hev; assumption.
    + rle_ok.
    + apply (ord_succ rle_order), Hev; assumption.
    + apply Hnr; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption].
    + apply Hem; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption].
    + rle_ok.
    + simpl; apply Hev; assumption.
    + simpl; apply Hev; assumption.
    + apply Hsr; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption].
    + rewrite (csubst_ext _ _ a Hsd); simpl; split; [reflexivity | apply Hev; assumption].
    + apply Hid; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption].
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
  - intros ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | | | | | | | A rho0 d0 | | | |]; simpl in Hca |- *;
      rle_other ca'.
    + subst ca'; apply (opt_ole_match2 rle (fun _ => I)).
      * apply rsys_le; intros C y; apply Hrb;
          [apply env_le_venv, env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact (dup_ext _ _ Hd)]
          | apply vle_shift, HT].
      * intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      * intros Ts b; apply Hre; [exact Hr | apply dscons_seq, Hd].
    + destruct ca' as [| | | | | | | A' rho0' d0' | | | |]; try contradiction.
      destruct Hca as (<- & Hd0 & Hr0).
      rewrite (ty_dsubst_ext A _ _ Hd0).
      apply Hev; [| apply seq_refl].
      apply env_le_econs; [exact Hw |]; apply env_le_econs; [apply vle_vtube, HT |].
      intros k; apply vle_vtube, Hev; [exact Hr0 | apply seq_refl].
  - intros A B rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_le_venv dshift _ _ Hr) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    assert (Hneu : rle
      (match readback_ty n A (venv dshift rho) (dup d),
             readback_ty n B (venv dshift rho) (dup d),
             rsys (nf (cshift (ccanon a)))
               (fun C => readback n (TSum A B) (venv (face_mgu C) (venv dshift rho))
                           (dcomp (face_mgu C) (dup d)) (vshift (face_mgu C) T)),
             readback n (TSum A B) rho (dscons r d) w with
       | Some A', Some B', Some Ts, Some b =>
           RNe (TSum A B) rho (dscons r' d) (com (TSum A' B') r r' (ccanon a) Ts b)
       | _, _, _, _ => RBot end)
      (match readback_ty m A (venv dshift rho') (dup d'),
             readback_ty m B (venv dshift rho') (dup d'),
             rsys (nf (cshift (ccanon a)))
               (fun C => readback m (TSum A B) (venv (face_mgu C) (venv dshift rho'))
                           (dcomp (face_mgu C) (dup d')) (vshift (face_mgu C) T')),
             readback m (TSum A B) rho' (dscons r d') w' with
       | Some A', Some B', Some Ts, Some b =>
           RNe (TSum A B) rho' (dscons r' d') (com (TSum A' B') r r' (ccanon a) Ts b)
       | _, _, _, _ => RBot end)).
    { apply (opt_ole_match4 rle (fun _ => I)).
      - intros y; apply Hrt; assumption.
      - intros y; apply Hrt; assumption.
      - apply rsys_le; intros C y; apply Hrb;
          [apply env_le_venv, Hrs | apply dcomp_seq; [apply seq_refl | exact Hu] | apply vle_shift, HT].
      - intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      - intros A' B' Ts b; apply rle_ne; [exact Hr | apply dscons_seq, Hd]. }
    pose proof (Hw dvar) as Hw0; destruct (w dvar) as [t | | | | | | | | a0 | a0 | |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction; exact Hneu; fail).
    + rewrite Hw0; exact Hneu.
    + destruct (w' dvar); try contradiction.
      rewrite (part_ty_ext _ _ A Hd).
      destruct (clauses_forall _ T is_rinl) eqn:E1, (clauses_forall _ T' is_rinl) eqn:E2.
      * simpl; apply Hev; [| apply seq_refl].
        apply env_le_econs; [apply (ord_out rle_order), Hw |].
        apply env_le_econs; [apply vle_vtube, (ord_out rle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rle _ _ _ _ HT (is_rinl_le rle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rle _ _ _ _ HT (is_rinl_gap rle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback_ty n B _ _); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_sum_bot; exact HC.
      * exact Hneu.
    + destruct (w' dvar); try contradiction.
      rewrite (part_ty_ext _ _ B Hd).
      destruct (clauses_forall _ T is_rinr) eqn:E1, (clauses_forall _ T' is_rinr) eqn:E2.
      * simpl; apply Hev; [| apply seq_refl].
        apply env_le_econs; [apply (ord_out rle_order), Hw |].
        apply env_le_econs; [apply vle_vtube, (ord_out rle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rle _ _ _ _ HT (is_rinr_le rle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rle _ _ _ _ HT (is_rinr_gap rle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback_ty n B _ _); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_sum_bot; exact HC.
      * exact Hneu.
    + exact I.
  - intros A a0 a1 rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_le_venv dshift _ _ Hr) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    assert (Hneu : rle
      (match readback_ty n A (venv dshift rho) (dup d),
             readback n A (venv dshift rho) (dup d) (eval n a0 (venv dshift rho) (dup d)),
             readback n A (venv dshift rho) (dup d) (eval n a1 (venv dshift rho) (dup d)),
             rsys (nf (cshift (ccanon a)))
               (fun C => readback n (TId A a0 a1) (venv (face_mgu C) (venv dshift rho))
                           (dcomp (face_mgu C) (dup d)) (vshift (face_mgu C) T)),
             readback n (TId A a0 a1) rho (dscons r d) w with
       | Some A', Some t0, Some t1, Some Ts, Some b =>
           RNe (TId A a0 a1) rho (dscons r' d) (com (TId A' t0 t1) r r' (ccanon a) Ts b)
       | _, _, _, _, _ => RBot end)
      (match readback_ty m A (venv dshift rho') (dup d'),
             readback m A (venv dshift rho') (dup d') (eval m a0 (venv dshift rho') (dup d')),
             readback m A (venv dshift rho') (dup d') (eval m a1 (venv dshift rho') (dup d')),
             rsys (nf (cshift (ccanon a)))
               (fun C => readback m (TId A a0 a1) (venv (face_mgu C) (venv dshift rho'))
                           (dcomp (face_mgu C) (dup d')) (vshift (face_mgu C) T')),
             readback m (TId A a0 a1) rho' (dscons r d') w' with
       | Some A', Some t0, Some t1, Some Ts, Some b =>
           RNe (TId A a0 a1) rho' (dscons r' d') (com (TId A' t0 t1) r r' (ccanon a) Ts b)
       | _, _, _, _, _ => RBot end)).
    { apply (opt_ole_match5 rle (fun _ => I)).
      - intros y; apply Hrt; assumption.
      - intros y; apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption].
      - intros y; apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption].
      - apply rsys_le; intros C y; apply Hrb;
          [apply env_le_venv, Hrs | apply dcomp_seq; [apply seq_refl | exact Hu] | apply vle_shift, HT].
      - intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      - intros A' t0 t1 Ts b; apply rle_ne; [exact Hr | apply dscons_seq, Hd]. }
    pose proof (Hw dvar) as Hw0; destruct (w dvar) as [t | | | | | | | | | | cb p |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction; exact Hneu; fail).
    + rewrite Hw0; exact Hneu.
    + destruct (w' dvar) as [| | | | | | | | | | cb2 p2 |]; try contradiction.
      destruct Hw0 as (<- & Hp).
      rewrite (part_ty_ext _ _ A Hd), (part_tm_ext _ _ a0 Hd), (part_tm_ext _ _ a1 Hd).
      destruct (clauses_forall _ T is_ridpair) eqn:E1, (clauses_forall _ T' is_ridpair) eqn:E2.
      * simpl; split; [exact (vidcof_le rle_order _ _ _ _ _ _ HT E1) |].
        apply Hev; [| apply seq_refl].
        apply env_le_econs; [apply (ord_idpath rle_order), Hw |].
        apply env_le_econs; [apply vle_vtube, (ord_idpath rle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rle _ _ _ _ HT (is_ridpair_le rle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rle _ _ _ _ HT (is_ridpair_gap rle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback n A _ _ (eval n a0 _ _)); [| exact I].
        destruct (readback n A _ _ (eval n a1 _ _)); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_id_bot; exact HC.
      * exact Hneu.
    + exact I.
  - intros C s rho rho' delta delta' wz wz' x x' Hr Hd Hwz Hx; simpl.
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | | | | | |];
      simpl in Hx0; rle_other (x' dvar).
    rewrite Hx0; destruct e;
      try solve [apply (opt_ole_match3 rle (fun _ => I));
        [ intros y; apply Hrt; [apply env_le_econs; [apply vle_refl | apply env_le_renv, Hr] | exact Hd]
        | intros y; apply Hrb; [apply env_le_econs; [apply vle_refl | exact Hr] | exact Hd | exact Hwz]
        | intros y; apply Hrb;
            [apply env_le_econs; [apply vle_refl | apply env_le_renv, env_le_renv, Hr] | exact Hd |
             apply Hev; [| exact Hd]; apply env_le_econs;
               [apply Hvr; [apply env_le_econs; [apply vle_refl | apply env_le_renv, env_le_renv, Hr]
                           | exact Hd]
               | apply env_le_econs; [apply vle_refl | apply env_le_renv, env_le_renv, Hr]]]
        | intros C' z' s'; apply Hre; [apply env_le_econs; assumption | exact Hd]]];
      [apply Hwz |].
    apply Hev; [| exact Hd]; apply env_le_econs;
      [ intros sigma; apply Hnr;
          [apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]
          | apply vle_shift, Hwz | apply vle_shift, (ord_pred rle_order), Hx]
      | apply env_le_econs; [apply (ord_pred rle_order), Hx | exact Hr]].
  - intros C rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | | | | | |];
      simpl in Hx0; rle_other (x' dvar).
    rewrite Hx0; apply (opt_ole_match1 rle (fun _ => I));
      [ intros y; apply Hrt; [apply env_le_econs; [apply vle_refl | apply env_le_renv, Hr] | exact Hd]
      | intros C'; apply Hre; [apply env_le_econs; assumption | exact Hd]].
  - intros C l r rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0;
      destruct (x dvar) as [e | A0 rho1 d1 e | | | | | | | a0 | a0 | |];
      simpl in Hx0; rle_other (x' dvar).
    + rewrite Hx0; rle_ok.
    + destruct (x' dvar) as [| A1 rho2 d2 e2 | | | | | | | | | |]; try contradiction.
      destruct Hx0 as (<- & Hd1 & <- & Hr1).
      assert (Hr1e : env_le rho1 rho2) by exact Hr1.
      assert (Hxv : forall A0,
        vle (fun sigma => reflect n A0 (venv sigma (renv S rho1)) (dcomp sigma d1) (var 0))
            (fun sigma => reflect m A0 (venv sigma (renv S rho2)) (dcomp sigma d2) (var 0)))
        by (intros A0'; apply Hvr; [apply env_le_renv, Hr1e | exact Hd1]).
      pose proof (env_le_renv S _ _ Hr) as HrS.
      destruct A0 as [| A B | A B | A a0 a1 | c T f B | | k | c | | | | A B | A a0 a1];
        try rle_ok.
      apply (opt_ole_match3 rle (fun _ => I)).
      * intros y; apply Hrt; [apply env_le_econs; [apply Hxv | exact HrS] | exact Hd].
      * intros y; apply Hrb;
          [apply env_le_econs; [intros sigma; exact (Hxv A sigma) | exact HrS] | exact Hd |
           apply Hev; [apply env_le_econs; [apply Hxv | exact HrS] | exact Hd]].
      * intros y; apply Hrb;
          [apply env_le_econs; [intros sigma; exact (Hxv B sigma) | exact HrS] | exact Hd |
           apply Hev; [apply env_le_econs; [apply Hxv | exact HrS] | exact Hd]].
      * intros C' l' r'; apply Hre; [apply env_le_econs; assumption | exact Hd].
    + destruct (x' dvar); try contradiction.
      apply Hev; [apply env_le_econs; [apply (ord_out rle_order), Hx | exact Hr] | exact Hd].
    + destruct (x' dvar); try contradiction.
      apply Hev; [apply env_le_econs; [apply (ord_out rle_order), Hx | exact Hr] | exact Hd].
  - intros A C c rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0;
      destruct (x dvar) as [e | A0 rho1 d1 e | | | | | | | | | a p |];
      simpl in Hx0; rle_other (x' dvar).
    + rewrite Hx0; rle_ok.
    + destruct (x' dvar) as [| A1 rho2 d2 e2 | | | | | | | | | |]; try contradiction.
      destruct Hx0 as (<- & Hd1 & <- & Hr1).
      assert (Hr1e : env_le rho1 rho2) by exact Hr1.
      pose proof (env_le_renv S _ _ Hr) as HrS.
      destruct A0 as [| A0 B | A0 B | A0 a0 a1 | c0 T f B | | k | c0 | | | | A0 B | A0 a0 a1];
        try rle_ok.
      pose proof (Hev a1 _ _ _ _ Hr1e Hd1) as Hva1.
      rewrite (ty_dsubst_ext A _ _ Hd).
      apply (opt_ole_match3 rle (fun _ => I)).
      * intros y; apply Hrt; assumption.
      * intros y; apply Hrt; [| exact Hd].
        apply env_le_econs; [| exact HrS].
        apply Hvr; [apply env_le_econs; [apply vle_ren, Hva1 | exact HrS] | apply seq_refl].
      * intros y; apply Hrb;
          [ apply env_le_econs; [apply Hev; [apply env_le_econs; [exact Hva1 | exact Hr] | apply seq_refl]
                                | exact Hr]
          | exact Hd | apply Hev; assumption].
      * intros A' C' c'; apply Hre; [| exact Hd].
        apply env_le_econs; [| exact Hr].
        intros sigma; simpl; split; [apply Hev; assumption | apply Hx].
    + destruct (x' dvar) as [| | | | | | | | | | a2 p2 |]; try contradiction.
      destruct Hx0 as (<- & _).
      rewrite (ty_dsubst_ext A _ _ Hd), (ty_dsubst_ext C _ _ Hd), (tm_dsubst_ext c _ _ Hd).
      apply Hev; [apply env_le_econs; [apply (ord_idpath rle_order), Hx | exact Hr] | apply seq_refl].
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply Hug, Hg].
    apply Hap; [apply Hfs, Hwf | apply vle_shift, Hg].
  - intros f f' a a' Hf Ha; destruct f; simpl in Hf |- *; rle_other f'.
    + subst; rle_ok.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & <- & Hf).
      destruct t; try rle_ok.
      destruct (readback n t1 r s a) eqn:E; [| exact I].
      rewrite (Hrb _ _ _ _ _ _ _ _ Hf Hd Ha E).
      apply Hre; [apply env_le_econs |]; assumption.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & Hf).
      apply Hev; [apply env_le_econs |]; assumption.
  - intros p p' r Hp; destruct p; simpl in Hp |- *; rle_other p'.
    + subst; rle_ok.
    + destruct p'; try contradiction; destruct Hp as (<- & Hd & <- & Hp).
      destruct t; try rle_ok.
      destruct r; [apply Hev; assumption | apply Hev; assumption |].
      apply Hre; [exact Hp | apply dscons_seq; exact Hd].
    + destruct p'; try contradiction; apply Hp.
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | | | | | | | | | |];
      simpl in Hb0; rle_other (b' dvar).
    rewrite Hb0; destruct e;
      try solve [apply (opt_ole_match3 rle (fun _ => I));
        [ intros y; apply Hrt; [apply env_le_econs; [apply vle_refl | apply env_le_renv, Hr] | exact Hd]
        | intros y; apply Hrb; [apply env_le_econs; [apply vle_refl | exact Hr] | exact Hd | exact Hw1]
        | intros y; apply Hrb; [apply env_le_econs; [apply vle_refl | exact Hr] | exact Hd | exact Hw2]
        | intros C' v1 v2; apply Hre; [apply env_le_econs; assumption | exact Hd]]];
      [apply Hw1 | apply Hw2].
  - intros C rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    assert (Hneu : forall e,
      rle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                 readback n C (econs vbase rho) delta wb,
                 readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
                   (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
           | Some C', Some b', Some l' => reflect n C (econs x rho) delta (s1ind C' b' l' e)
           | _, _, _ => RBot end)
          (match readback_ty m C (econs vvar0 (renv S rho')) delta',
                 readback m C (econs vbase rho') delta' wb',
                 readback m C (econs vloop0 (venv dshift rho'))
                   (dcomp dshift delta')
                   (fun sigma => vpapp m (wl' (dcomp sigma dshift)) (sigma 0)) with
           | Some C', Some b', Some l' => reflect m C (econs x' rho') delta' (s1ind C' b' l' e)
           | _, _, _ => RBot end)).
    { intros e; apply (opt_ole_match3 rle (fun _ => I)).
      - intros y; apply Hrt; [apply env_le_econs; [apply vle_refl | apply env_le_renv, Hr] | exact Hd].
      - intros y; apply Hrb; [apply env_le_econs; [apply vle_refl | exact Hr] | exact Hd | exact Hwb].
      - intros y; apply Hrb;
          [apply env_le_econs; [apply vle_refl | apply env_le_venv, Hr]
          | apply dcomp_seq; [apply seq_refl | exact Hd] | intros sigma; apply Hpa, Hwl].
      - intros C' b' l'; apply Hre; [apply env_le_econs; assumption | exact Hd]. }
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | r r' a t u | | | | |];
      simpl in Hx0; rle_other (x' dvar).
    + rewrite Hx0; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar) as [| | | | | | r2 r2' a2 t2 u2 | | | | |]; try contradiction.
      destruct Hx0 as (<- & <- & <- & Ht & Hu).
      rewrite (ty_dsubst_ext C _ _ Hd).
      apply Hev; [| apply seq_refl].
      repeat apply env_le_econs; try assumption.
      intros sigma; simpl; intros s; apply Ht.
  - intros A rho rho' delta delta' e Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl.
    + rle_ok.
    + apply rle_ne; assumption.
    + apply rle_ne; assumption.
    + apply rle_ne; assumption.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
        [apply Hre; assumption | apply rle_ne; assumption].
    + rle_ok.
    + rle_ok.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |]; simpl in Hc;
        rle_other (eval m c rho' delta' dvar).
      * rewrite Hc; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); apply Hre; [exact Hr0 | exact Hd0].
    + rle_ok.
    + rle_ok.
    + rle_ok.
    + apply rle_ne; assumption.
    + apply rle_ne; assumption.
  - intros a b H; destruct a; simpl in H |- *; rle_other b.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; apply Hre; assumption.
    + destruct b; try contradiction; destruct H; assumption.
  - intros a b x y H Hx; destruct a; simpl in H |- *; rle_other b.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; apply Hre; [apply env_le_econs |]; assumption.
    + destruct b; try contradiction; destruct H; assumption.
  - intros a b H; destruct a; simpl in H |- *; rle_other b.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; rewrite (csubst_ext _ _ c Hd); apply Hre; assumption.
    + destruct b; try contradiction; exact H.
  - intros A rho rho' delta delta' v v' x Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1];
      simpl in E |- *.
    + exact (rnfo_le _ _ (Hv dvar) _ E).
    + destruct (readback n B _ delta _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E1); [| | reflexivity].
      * apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
        apply env_le_renv, Hr.
      * intros sigma; apply Hap; [apply rle_ren, Hv |].
        apply vle_shift, Hvr; [apply env_le_renv, Hr | exact Hd].
    + destruct (readback n A rho delta _) eqn:E1; [| discriminate].
      destruct (readback n B _ delta _) eqn:E2; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd _ E1); [intros sigma; apply Hfs, Hv |].
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E2); [| | reflexivity].
      * apply env_le_econs; [intros sigma; apply Hfs, Hv | exact Hr].
      * intros sigma; apply Hsn; [apply Hv |].
        apply vle_shift; intros s; apply Hfs, Hv.
    + destruct (readback n A _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ _ _ E1); [apply env_le_venv, Hr | | | reflexivity].
      * intros [| i]; [reflexivity | apply dcomp_seq; [apply seq_refl | exact Hd]].
      * intros sigma; apply Hpa, Hv.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrb _ _ _ _ _ _ _ _ Hr Hd Hv E) |].
      destruct (rbsys _ _) eqn:E0; [| discriminate].
      destruct (readback n B _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) Hv) E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (env_le_venv _ _ _ Hr)
        (dcomp_seq _ _ _ _ (seq_refl _) Hd) (vle_shift _ _ _ Hv)) E0).
      reflexivity.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | r r' a t u | | | | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar) as [| | | | | | r2 r2' a2 t2 u2 | | | | |]; try contradiction.
        destruct Hv0 as (<- & <- & <- & Ht & Hu).
        destruct (rsys _ _) eqn:E0; [| discriminate].
        destruct (readback n TS1 rho delta u) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd Hu E1).
        assert (Ht' : vle t t2) by exact Ht.
        rewrite (rsys_le _ _
          (fun C => readback m TS1 rho' delta' (vshift (face_mgu C) t2))
          (fun C y => Hrb _ _ _ _ _ _ _ y Hr Hd (vle_shift _ _ _ Ht')) _ E0).
        exact E.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | A rho0 d0 | | | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction.
        destruct Hv0 as (<- & Hd0 & Hr0); exact (Hrc _ _ _ _ _ _ _ Hr0 Hd0 E).
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |];
        simpl in Hc; rb_other (eval m c rho' delta' dvar) E; try discriminate.
      * rewrite Hc; exact (rnfo_le _ _ (Hv dvar) _ E).
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); exact (Hrb _ _ _ _ _ _ _ _ Hr0 Hd0 Hv E).
    + exact (rnfo_le _ _ (Hv dvar) _ E).
    + exact (rnfo_le _ _ (Hv dvar) _ E).
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | | | | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      rewrite Hv0; exact E.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | A0 r0 d0 e | | | | | | | a0 | a0 | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (_ & _ & <- & _); exact E.
      * destruct (v' dvar); try contradiction.
        destruct (readback n A rho delta (vout v)) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (ord_out rle_order _ _ Hv) E1); exact E.
      * destruct (v' dvar); try contradiction.
        destruct (readback n B rho delta (vout v)) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (ord_out rle_order _ _ Hv) E1); exact E.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | A0 r0 d0 e | | | | | | | | | c p |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (_ & _ & <- & _); exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (<- & _).
        destruct (readback n (TPath (ty_dshift A) a0 a1) rho delta (vidpath v)) eqn:E1;
          [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (ord_idpath rle_order _ _ Hv) E1); exact E.
  - intros A rho rho' delta delta' X Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1];
      simpl in E |- *.
    + exact E.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrt _ _ _ _ _ _ (env_le_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrt _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys_ty _ _) eqn:E0; [| discriminate].
      destruct (rbsys _ _) eqn:E2; [| discriminate].
      destruct (readback_ty n B _ _) eqn:E1; [| discriminate].
      pose proof (fun e => env_le_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      rewrite (rbsys_ty_mono _ _ _ _ (fun e x => Hrt _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (Hr' e) (Hd' e)
        (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
    + exact E.
    + exact E.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |];
        simpl in Hc; rb_other (eval m c rho' delta' dvar) E; try discriminate.
      * rewrite Hc; exact E.
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); exact (Hrt _ _ _ _ _ _ Hr0 Hd0 E).
    + exact E.
    + exact E.
    + exact E.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B rho delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1), (Hrt _ _ _ _ _ _ Hr Hd E2); exact E.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback n A rho delta (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho delta (eval n a1 rho delta)) eqn:E3; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
  - intros l A rho rho' delta delta' x Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c | | | | A B | A a0 a1];
      simpl in E |- *.
    + exact E.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_code n l A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrc _ _ _ _ _ _ _ (env_le_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ c Hd) in E; destruct (decide _ _);
        [exact (Hrc _ _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys (fun e => readback_code _ _ _ _ _) _) eqn:E0; [| discriminate].
      destruct (rbsys (fun e => readback _ _ _ _ _) _) eqn:E2; [| discriminate].
      destruct (readback_code n l B rho delta) eqn:E1; [| discriminate].
      pose proof (fun e => env_le_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrc _ _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (Hr' e) (Hd' e)
        (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
    + exact E.
    + exact E.
    + exact (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E).
    + exact E.
    + exact E.
    + exact E.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B rho delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1), (Hrc _ _ _ _ _ _ _ Hr Hd E2); exact E.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback n A rho delta (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho delta (eval n a1 rho delta)) eqn:E3; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
Qed.
