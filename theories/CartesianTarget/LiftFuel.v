(** Monotonicity of C5's evaluation in the lift order of LiftOrder.v:
    evaluation, its compositions at a decoding, a sum and an identity
    type, [natrec], [emptyrec], [sumrec], [idJ], [unglue], application,
    [if], [s1ind], the projections and readback of codes, from readings,
    environments and stages below to readings above in the lift order,
    and reflection, readback and readback of types at a type on the
    left and the same type or its lift ([ty_lift]) on the right, from
    the fuel [n] to any fuel from [2n]. Readback at a decoding and at
    its lift gives the same normal form, as in the example at the end.

    Source: Written here, following C4's LiftFuel.v
    (CartesianUniverses), and C5's Fuel.v for the cases of the new types
    and eliminators, stated at a type on the left and the same type or
    its lift on the right where a neutral's type enters them.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianTarget Require Import SyntaxLaws Equivalences.
From Loquat.CartesianTarget Require Export Fuel LiftOrder.

(** * A type and its lift *)

(** [tlle A A']: [A'] is [A] or its lift. *)
Definition tlle (A A' : ty) : Prop := A' = A \/ A' = ty_lift A.

Lemma tlle_refl A : tlle A A.
Proof. left; reflexivity. Qed.

Lemma tlle_lift A : tlle A (ty_lift A).
Proof. right; reflexivity. Qed.

(** A type the lift keeps, as [bool], the circle and the universes. *)
Lemma tlle_fix A A' : ty_lift A = A -> tlle A A' -> A' = A.
Proof. intros E [-> | ->]; [reflexivity | exact E]. Qed.

Ltac tlle_ok := first [apply tlle_refl | apply tlle_lift].

Lemma tlle_pi A B C : tlle (TPi A B) C -> exists A' B', C = TPi A' B' /\ tlle A A' /\ tlle B B'.
Proof. intros [-> | ->]; do 2 eexists; (split; [reflexivity | split]); tlle_ok. Qed.

Lemma tlle_sigma A B C : tlle (TSigma A B) C ->
  exists A' B', C = TSigma A' B' /\ tlle A A' /\ tlle B B'.
Proof. intros [-> | ->]; do 2 eexists; (split; [reflexivity | split]); tlle_ok. Qed.

Lemma tlle_path A a0 a1 C : tlle (TPath A a0 a1) C -> exists A', C = TPath A' a0 a1 /\ tlle A A'.
Proof. intros [-> | ->]; eexists; (split; [reflexivity |]); tlle_ok. Qed.

Lemma tlle_glue a T f B C : tlle (TGlue a T f B) C ->
  exists T' B', C = TGlue a T' f B' /\ tlle T T' /\ tlle B B'.
Proof. intros [-> | ->]; do 2 eexists; (split; [reflexivity | split]); tlle_ok. Qed.

Lemma tlle_sum A B C : tlle (TSum A B) C -> exists A' B', C = TSum A' B' /\ tlle A A' /\ tlle B B'.
Proof. intros [-> | ->]; do 2 eexists; (split; [reflexivity | split]); tlle_ok. Qed.

Lemma tlle_id A a0 a1 C : tlle (TId A a0 a1) C -> exists A', C = TId A' a0 a1 /\ tlle A A'.
Proof. intros [-> | ->]; eexists; (split; [reflexivity |]); tlle_ok. Qed.

Lemma tlle_path_dshift A A' a0 a1 : tlle A A' ->
  tlle (TPath (ty_dshift A) a0 a1) (TPath (ty_dshift A') a0 a1).
Proof.
  intros [-> | ->]; [apply tlle_refl |]; right; cbn [ty_lift].
  unfold ty_dshift; rewrite ty_dsubst_lift; reflexivity.
Qed.

(** The type of equivalences lifted is that of the lifted parts. *)
Lemma ty_lift_equiv T B : ty_lift (equiv T B) = equiv (ty_lift T) (ty_lift B).
Proof.
  unfold equiv, contractible, hfiber, ty_dshift; cbn [ty_lift].
  repeat first [progress cbn [ty_lift] | rewrite <- ty_ren_lift | rewrite <- ty_dsubst_lift]; reflexivity.
Qed.

(** A Glue type's parts are both kept or both lifted, and so is the type
    of its equivalences. *)
Lemma tlle_glue_equiv a T f B T' B' : tlle (TGlue a T f B) (TGlue a T' f B') ->
  tlle (equiv T B) (equiv T' B').
Proof.
  intros [E | E]; injection E as -> ->; [apply tlle_refl |].
  rewrite <- ty_lift_equiv; apply tlle_lift.
Qed.

Lemma tlle_el c C : tlle (TEl c) C -> C = TEl c \/ C = TEl (clift c).
Proof. intros [-> | ->]; [left | right]; reflexivity. Qed.

(** A neutral reflected at a type and at the same type or its lift. *)
Lemma rlle_ne_tlle A A' rho rho' delta delta' e :
  tlle A A' -> env_lle rho rho' -> seq delta delta' ->
  rlle (RNe A rho delta e) (RNe A' rho' delta' e).
Proof. intros HA H Hd; simpl; repeat split; [exact HA | exact Hd | apply H]. Qed.

(** * Monotonicity *)

(** Closes an [rlle] goal between equal readings. *)
Ltac rlle_ok := first [reflexivity | apply rlle_refl | exact I].
Ltac rlle_other b := try (destruct b; try contradiction; rlle_ok; fail).

Theorem lift_fuel_mono n : forall m, 2 * n <= m ->
  (forall t rho rho' delta delta', env_lle rho rho' -> seq delta delta' ->
     vlle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall ca ca' c rho rho' d d' r r' a T T' w w', rlle ca ca' -> env_lle rho rho' ->
     seq d d' -> vlle T T' -> vlle w w' ->
     rlle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w')) /\
  (forall A B rho rho' d d' r r' a T T' w w', env_lle rho rho' -> seq d d' -> vlle T T' -> vlle w w' ->
     rlle (vcom_sum n A B rho d r r' a T w) (vcom_sum m A B rho' d' r r' a T' w')) /\
  (forall A a0 a1 rho rho' d d' r r' a T T' w w', env_lle rho rho' -> seq d d' -> vlle T T' ->
     vlle w w' ->
     rlle (vcom_id n A a0 a1 rho d r r' a T w) (vcom_id m A a0 a1 rho' d' r r' a T' w')) /\
  (forall C s rho rho' delta delta' wz wz' x x', env_lle rho rho' -> seq delta delta' ->
     vlle wz wz' -> vlle x x' ->
     rlle (vnatrec n C s rho delta wz x) (vnatrec m C s rho' delta' wz' x')) /\
  (forall C rho rho' delta delta' x x', env_lle rho rho' -> seq delta delta' -> vlle x x' ->
     rlle (vemptyrec n C rho delta x) (vemptyrec m C rho' delta' x')) /\
  (forall C l r rho rho' delta delta' x x', env_lle rho rho' -> seq delta delta' -> vlle x x' ->
     rlle (vsumrec n C l r rho delta x) (vsumrec m C l r rho' delta' x')) /\
  (forall A C c rho rho' delta delta' x x', env_lle rho rho' -> seq delta delta' -> vlle x x' ->
     rlle (vidJ n A C c rho delta x) (vidJ m A C c rho' delta' x')) /\
  (forall a rho rho' delta delta' wf wf' g g', env_lle rho rho' -> seq delta delta' ->
     vlle wf wf' -> vlle g g' ->
     vlle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g')) /\
  (forall f f' a a', rlle f f' -> vlle a a' -> rlle (vapp n f a) (vapp m f' a')) /\
  (forall p p' r, rlle p p' -> rlle (vpapp n p r) (vpapp m p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', env_lle rho rho' ->
     seq delta delta' -> vlle b b' -> vlle w1 w1' -> vlle w2 w2' ->
     rlle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2')) /\
  (forall C rho rho' delta delta' wb wb' wl wl' x x', env_lle rho rho' ->
     seq delta delta' -> vlle wb wb' -> vlle wl wl' -> vlle x x' ->
     rlle (vs1ind n C rho delta wb wl x) (vs1ind m C rho' delta' wb' wl' x')) /\
  (forall A A' rho rho' delta delta' e, tlle A A' -> env_lle rho rho' -> seq delta delta' ->
     rlle (reflect n A rho delta e) (reflect m A' rho' delta' e)) /\
  (forall a b, rlle a b -> rlle (vfst n a) (vfst m b)) /\
  (forall a b x y, rlle a b -> vlle x y -> rlle (vsnd n a x) (vsnd m b y)) /\
  (forall a b, rlle a b -> rlle (vunglue n a) (vunglue m b)) /\
  (forall A A' rho rho' delta delta' v v' x, tlle A A' -> env_lle rho rho' ->
     seq delta delta' -> vlle v v' ->
     readback n A rho delta v = Some x -> readback m A' rho' delta' v' = Some x) /\
  (forall A A' rho rho' delta delta' X, tlle A A' -> env_lle rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = Some X -> readback_ty m A' rho' delta' = Some X) /\
  (forall l A rho rho' delta delta' x, env_lle rho rho' -> seq delta delta' ->
     readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x).
Proof.
  induction n as [| n IH]; intros m Hm.
  { repeat split; intros; simpl in *; try discriminate; try exact I; intros s; exact I. }

  destruct m as [| m]; [lia |].
  destruct (IH m ltac:(lia))
    as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & Hun & Hap & Hpa & Hif & Hs1 & HreL & Hfs & Hsn & Hug & HrbL & HrtL & Hrc).
  (* Reflection and readback at the same type on both sides. *)
  assert (Hre : forall A rho rho' delta delta' e, env_lle rho rho' -> seq delta delta' ->
    rlle (reflect n A rho delta e) (reflect m A rho' delta' e))
    by (intros; apply HreL; [apply tlle_refl | assumption | assumption]).
  assert (Hrb : forall A rho rho' delta delta' v v' x, env_lle rho rho' -> seq delta delta' ->
    vlle v v' -> readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x)
    by (intros; eapply HrbL; [apply tlle_refl | eassumption ..]).
  assert (Hrt : forall A rho rho' delta delta' X, env_lle rho rho' -> seq delta delta' ->
    readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X)
    by (intros; eapply HrtL; [apply tlle_refl | eassumption ..]).
  (* The variable [0] reflected at every stage. *)
  assert (HvrL : forall A A' rho rho' delta delta', tlle A A' -> env_lle rho rho' ->
    seq delta delta' ->
    vlle (fun sigma => reflect n A (venv sigma rho) (dcomp sigma delta) (var 0))
        (fun sigma => reflect m A' (venv sigma rho') (dcomp sigma delta') (var 0))).
  { intros A A' rho rho' delta delta' HA Hr Hd sigma; apply HreL;
      [exact HA | apply env_lle_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]. }
  assert (Hvr : forall A rho rho' delta delta', env_lle rho rho' -> seq delta delta' ->
    vlle (fun sigma => reflect n A (venv sigma rho) (dcomp sigma delta) (var 0))
        (fun sigma => reflect m A (venv sigma rho') (dcomp sigma delta') (var 0)))
    by (intros; apply HvrL; [apply tlle_refl | assumption | assumption]).
  (* A lifted code costs one step more than the code. *)
  assert (Hevl : forall c rho rho' delta delta', env_lle rho rho' -> seq delta delta' ->
    vlle (fun sigma => rlift (eval n c rho delta sigma)) (eval m (clift c) rho' delta')).
  { destruct m as [| m]; [lia |]; intros c rho rho' delta delta' Hr Hd sigma; simpl.
    apply rlle_lift, (proj1 (IH m ltac:(lia))); assumption. }
  repeat split.
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                  | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                  | a | | t | C z s t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                  | a b | a a0 a1];
    simpl; intros sigma; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd.
    + apply Hr.
    + rlle_ok.
    + rlle_ok.
    + apply Hif; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption
                 | apply vlle_shift, Hev; assumption | apply vlle_shift, Hev; assumption].
    + simpl; repeat split; [exact Hsd | apply env_lle_venv, Hr].
    + apply Hap; [apply Hev; assumption | apply vlle_shift, Hev; assumption].
    + split; apply Hev; assumption.
    + apply Hfs, Hev; assumption.
    + apply Hsn; [apply Hev; assumption |].
      apply vlle_shift; intros s; apply Hfs, Hev; assumption.
    + intros r; apply Hev; [apply env_lle_venv, Hr | apply dscons_seq, Hsd].
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, Hev; assumption.
    + assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      assert (Hrt' : env_lle (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho')))
        by (apply env_lle_venv, env_lle_venv, Hr).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rlle_stuck; apply Hev; assumption.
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
        apply Hce; [apply Hev; assumption | apply env_lle_venv, Hr | exact Hsd
                   | apply Hev; assumption | apply vlle_shift, Hev; assumption].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rlle_stuck_nat; apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply rlle_stuck_empty; apply Hev; assumption.
      * rlle_ok.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply Hcs; [apply env_lle_venv, Hr | exact Hsd | apply Hev; assumption
                   | apply vlle_shift, Hev; assumption].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; assumption |].
        apply Hci; [apply env_lle_venv, Hr | exact Hsd | apply Hev; assumption
                   | apply vlle_shift, Hev; assumption].
    + rlle_ok.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; [assumption | assumption | apply Hev; assumption | apply Hev; assumption].
    + rlle_ok.
    + rewrite (dsubst_ext _ _ r Hd); rlle_ok.
    + apply Hs1; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption
                 | apply vlle_shift, Hev; assumption | apply vlle_shift, Hev; assumption].
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _);
        [apply Hev; assumption | apply vlle_code; assumption].
    + apply rlle_lift, Hev; assumption.
    + rlle_ok.
    + apply (ord_succ rlle_order), Hev; assumption.
    + apply Hnr; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption
                 | apply vlle_shift, Hev; assumption].
    + apply Hem; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption].
    + rlle_ok.
    + simpl; apply Hev; assumption.
    + simpl; apply Hev; assumption.
    + apply Hsr; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption].
    + rewrite (csubst_ext _ _ a Hsd); simpl; split; [reflexivity | apply Hev; assumption].
    + apply Hid; [apply env_lle_venv, Hr | exact Hsd | apply vlle_shift, Hev; assumption].
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
    + apply vlle_code; assumption.
  - intros ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | | | | | | | A rho0 d0 | | | |]; simpl in Hca |- *;
      rlle_other ca'.
    + subst ca'; apply (opt_ole_match2 rlle (fun _ => I)).
      * apply rsys_le; intros C y; apply Hrb;
          [apply env_lle_venv, env_lle_venv, Hr | apply dcomp_seq; [apply seq_refl | exact (dup_ext _ _ Hd)]
          | apply vlle_shift, HT].
      * intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      * intros Ts b; apply Hre; [exact Hr | apply dscons_seq, Hd].
    + destruct ca' as [| | | | | | | A' rho0' d0' | | | |]; try contradiction.
      destruct Hca as (<- & Hd0 & Hr0).
      rewrite (ty_dsubst_ext A _ _ Hd0).
      apply Hev; [| apply seq_refl].
      apply env_lle_econs; [exact Hw |]; apply env_lle_econs; [apply vlle_vtube, HT |].
      intros k; apply vlle_vtube, Hev; [exact Hr0 | apply seq_refl].
  - intros A B rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_lle_venv dshift _ _ Hr) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    assert (Hneu : rlle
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
    { apply (opt_ole_match4 rlle (fun _ => I)).
      - intros y; apply Hrt; assumption.
      - intros y; apply Hrt; assumption.
      - apply rsys_le; intros C y; apply Hrb;
          [apply env_lle_venv, Hrs | apply dcomp_seq; [apply seq_refl | exact Hu] | apply vlle_shift, HT].
      - intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      - intros A' B' Ts b; apply rlle_ne; [exact Hr | apply dscons_seq, Hd]. }
    pose proof (Hw dvar) as Hw0; destruct (w dvar) as [t | | | | | | | | a0 | a0 | |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction; exact Hneu; fail).
    + rewrite Hw0; exact Hneu.
    + destruct (w' dvar); try contradiction.
      rewrite (part_ty_ext _ _ A Hd).
      destruct (clauses_forall _ T is_rinl) eqn:E1, (clauses_forall _ T' is_rinl) eqn:E2.
      * simpl; apply Hev; [| apply seq_refl].
        apply env_lle_econs; [apply (ord_out rlle_order), Hw |].
        apply env_lle_econs; [apply vlle_vtube, (ord_out rlle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rlle _ _ _ _ HT (is_rinl_le rlle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rlle _ _ _ _ HT (is_rinl_gap rlle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback_ty n B _ _); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_sum_bot; exact HC.
      * exact Hneu.
    + destruct (w' dvar); try contradiction.
      rewrite (part_ty_ext _ _ B Hd).
      destruct (clauses_forall _ T is_rinr) eqn:E1, (clauses_forall _ T' is_rinr) eqn:E2.
      * simpl; apply Hev; [| apply seq_refl].
        apply env_lle_econs; [apply (ord_out rlle_order), Hw |].
        apply env_lle_econs; [apply vlle_vtube, (ord_out rlle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rlle _ _ _ _ HT (is_rinr_le rlle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rlle _ _ _ _ HT (is_rinr_gap rlle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback_ty n B _ _); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_sum_bot; exact HC.
      * exact Hneu.
    + exact I.
  - intros A a0 a1 rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_lle_venv dshift _ _ Hr) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    assert (Hneu : rlle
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
    { apply (opt_ole_match5 rlle (fun _ => I)).
      - intros y; apply Hrt; assumption.
      - intros y; apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption].
      - intros y; apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption].
      - apply rsys_le; intros C y; apply Hrb;
          [apply env_lle_venv, Hrs | apply dcomp_seq; [apply seq_refl | exact Hu] | apply vlle_shift, HT].
      - intros y; apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      - intros A' t0 t1 Ts b; apply rlle_ne; [exact Hr | apply dscons_seq, Hd]. }
    pose proof (Hw dvar) as Hw0; destruct (w dvar) as [t | | | | | | | | | | cb p |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction; exact Hneu; fail).
    + rewrite Hw0; exact Hneu.
    + destruct (w' dvar) as [| | | | | | | | | | cb2 p2 |]; try contradiction.
      destruct Hw0 as (<- & Hp).
      rewrite (part_ty_ext _ _ A Hd), (part_tm_ext _ _ a0 Hd), (part_tm_ext _ _ a1 Hd).
      destruct (clauses_forall _ T is_ridpair) eqn:E1, (clauses_forall _ T' is_ridpair) eqn:E2.
      * simpl; split; [exact (vidcof_le rlle_order _ _ _ _ _ _ HT E1) |].
        apply Hev; [| apply seq_refl].
        apply env_lle_econs; [apply (ord_idpath rlle_order), Hw |].
        apply env_lle_econs; [apply vlle_vtube, (ord_idpath rlle_order), HT | exact Hr].
      * rewrite (clauses_forall_le rlle _ _ _ _ HT (is_ridpair_le rlle_order) E1) in E2; discriminate.
      * destruct (clauses_forall_gap rlle _ _ _ _ HT (is_ridpair_gap rlle_order) E1 E2) as (C & Hin & Hok & HC).
        destruct (readback_ty n A _ _); [| exact I].
        destruct (readback n A _ _ (eval n a0 _ _)); [| exact I].
        destruct (readback n A _ _ (eval n a1 _ _)); [| exact I].
        destruct (rsys _ _) eqn:ER; [| exact I].
        exfalso; apply (rsys_some _ _ _ ER C Hin Hok); apply readback_id_bot; exact HC.
      * exact Hneu.
    + exact I.
  - intros C s rho rho' delta delta' wz wz' x x' Hr Hd Hwz Hx; simpl.
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | | | | | |];
      simpl in Hx0; rlle_other (x' dvar).
    rewrite Hx0; destruct e;
      try solve [apply (opt_ole_match3 rlle (fun _ => I));
        [ intros y; apply Hrt; [apply env_lle_econs; [apply vlle_refl | apply env_lle_renv, Hr] | exact Hd]
        | intros y; apply Hrb; [apply env_lle_econs; [apply vlle_refl | exact Hr] | exact Hd | exact Hwz]
        | intros y; apply Hrb;
            [apply env_lle_econs; [apply vlle_refl | apply env_lle_renv, env_lle_renv, Hr] | exact Hd |
             apply Hev; [| exact Hd]; apply env_lle_econs;
               [apply Hvr; [apply env_lle_econs; [apply vlle_refl | apply env_lle_renv, env_lle_renv, Hr]
                           | exact Hd]
               | apply env_lle_econs; [apply vlle_refl | apply env_lle_renv, env_lle_renv, Hr]]]
        | intros C' z' s'; apply Hre; [apply env_lle_econs; assumption | exact Hd]]];
      [apply Hwz |].
    apply Hev; [| exact Hd]; apply env_lle_econs;
      [ intros sigma; apply Hnr;
          [apply env_lle_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]
          | apply vlle_shift, Hwz | apply vlle_shift, (ord_pred rlle_order), Hx]
      | apply env_lle_econs; [apply (ord_pred rlle_order), Hx | exact Hr]].
  - intros C rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | | | | | |];
      simpl in Hx0; rlle_other (x' dvar).
    rewrite Hx0; apply (opt_ole_match1 rlle (fun _ => I));
      [ intros y; apply Hrt; [apply env_lle_econs; [apply vlle_refl | apply env_lle_renv, Hr] | exact Hd]
      | intros C'; apply Hre; [apply env_lle_econs; assumption | exact Hd]].
  - intros C l r rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0;
      destruct (x dvar) as [e | A0 rho1 d1 e | | | | | | | a0 | a0 | |];
      simpl in Hx0; rlle_other (x' dvar).
    + rewrite Hx0; rlle_ok.
    + destruct (x' dvar) as [| A1 rho2 d2 e2 | | | | | | | | | |]; try contradiction.
      destruct Hx0 as (HA0 & Hd1 & <- & Hr1).
      assert (Hr1e : env_lle rho1 rho2) by exact Hr1.
      assert (Hxv : forall X X', tlle X X' ->
        vlle (fun sigma => reflect n X (venv sigma (renv S rho1)) (dcomp sigma d1) (var 0))
             (fun sigma => reflect m X' (venv sigma (renv S rho2)) (dcomp sigma d2) (var 0)))
        by (intros X X' HX; apply HvrL; [exact HX | apply env_lle_renv, Hr1e | exact Hd1]).
      pose proof (env_lle_renv S _ _ Hr) as HrS.
      destruct A0 as [| A B | A B | A a0 a1 | c T f B | | k | c | | | | A B | A a0 a1];
        try (destruct HA0 as [-> | ->]; simpl; rlle_ok; fail).
      destruct (tlle_sum _ _ _ HA0) as (A' & B' & -> & HA1 & HB1); simpl.
      apply (opt_ole_match3 rlle (fun _ => I)).
      * intros y; apply Hrt; [apply env_lle_econs; [apply Hxv, HA0 | exact HrS] | exact Hd].
      * intros y; apply Hrb;
          [apply env_lle_econs; [intros sigma; exact (Hxv A A' HA1 sigma) | exact HrS] | exact Hd |
           apply Hev; [apply env_lle_econs; [apply (Hxv A A' HA1) | exact HrS] | exact Hd]].
      * intros y; apply Hrb;
          [apply env_lle_econs; [intros sigma; exact (Hxv B B' HB1 sigma) | exact HrS] | exact Hd |
           apply Hev; [apply env_lle_econs; [apply (Hxv B B' HB1) | exact HrS] | exact Hd]].
      * intros C' l' r'; apply Hre; [apply env_lle_econs; assumption | exact Hd].
    + destruct (x' dvar); try contradiction.
      apply Hev; [apply env_lle_econs; [apply (ord_out rlle_order), Hx | exact Hr] | exact Hd].
    + destruct (x' dvar); try contradiction.
      apply Hev; [apply env_lle_econs; [apply (ord_out rlle_order), Hx | exact Hr] | exact Hd].
  - intros A C c rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0;
      destruct (x dvar) as [e | A0 rho1 d1 e | | | | | | | | | a p |];
      simpl in Hx0; rlle_other (x' dvar).
    + rewrite Hx0; rlle_ok.
    + destruct (x' dvar) as [| A1 rho2 d2 e2 | | | | | | | | | |]; try contradiction.
      destruct Hx0 as (HA0 & Hd1 & <- & Hr1).
      assert (Hr1e : env_lle rho1 rho2) by exact Hr1.
      pose proof (env_lle_renv S _ _ Hr) as HrS.
      destruct A0 as [| A0 B | A0 B | A0 a0 a1 | c0 T f B | | k | c0 | | | | A0 B | A0 a0 a1];
        try (destruct HA0 as [-> | ->]; simpl; rlle_ok; fail).
      destruct (tlle_id _ _ _ _ HA0) as (A2 & -> & _); simpl.
      pose proof (Hev a1 _ _ _ _ Hr1e Hd1) as Hva1.
      rewrite (ty_dsubst_ext A _ _ Hd).
      apply (opt_ole_match3 rlle (fun _ => I)).
      * intros y; apply Hrt; assumption.
      * intros y; apply Hrt; [| exact Hd].
        apply env_lle_econs; [| exact HrS].
        apply Hvr; [apply env_lle_econs; [apply vlle_ren, Hva1 | exact HrS] | apply seq_refl].
      * intros y; apply Hrb;
          [ apply env_lle_econs; [apply Hev; [apply env_lle_econs; [exact Hva1 | exact Hr] | apply seq_refl]
                                | exact Hr]
          | exact Hd | apply Hev; assumption].
      * intros A' C' c'; apply Hre; [| exact Hd].
        apply env_lle_econs; [| exact Hr].
        intros sigma; simpl; split; [apply Hev; assumption | apply Hx].
    + destruct (x' dvar) as [| | | | | | | | | | a2 p2 |]; try contradiction.
      destruct Hx0 as (<- & _).
      rewrite (ty_dsubst_ext A _ _ Hd), (ty_dsubst_ext C _ _ Hd), (tm_dsubst_ext c _ _ Hd).
      apply Hev; [apply env_lle_econs; [apply (ord_idpath rlle_order), Hx | exact Hr] | apply seq_refl].
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply Hug, Hg].
    apply Hap; [apply Hfs, Hwf | apply vlle_shift, Hg].
  - intros f f' a a' Hf Ha; destruct f; simpl in Hf |- *.
    + subst; rlle_ok.
    + destruct f'; try contradiction; destruct Hf as (HA & Hd & <- & Hf).
      destruct HA as [-> | ->]; destruct t; simpl; try rlle_ok;
        destruct (readback n t1 r s a) eqn:E; try exact I.
      * rewrite (Hrb _ _ _ _ _ _ _ _ Hf Hd Ha E).
        apply Hre; [apply env_lle_econs |]; assumption.
      * rewrite (HrbL _ _ _ _ _ _ _ _ _ (tlle_lift _) Hf Hd Ha E).
        apply HreL; [apply tlle_lift | apply env_lle_econs | ]; assumption.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & Hf).
      apply Hev; [apply env_lle_econs |]; assumption.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + destruct f'; try contradiction; rlle_ok.
    + exact I.
  - intros p p' r Hp; destruct p; simpl in Hp |- *.
    + subst; rlle_ok.
    + destruct p'; try contradiction; destruct Hp as (HA & Hd & <- & Hp).
      destruct HA as [-> | ->]; destruct t; simpl; try rlle_ok;
        (destruct r; [apply Hev; assumption | apply Hev; assumption |]).
      * apply Hre; [exact Hp | apply dscons_seq; exact Hd].
      * apply HreL; [apply tlle_lift | exact Hp | apply dscons_seq; exact Hd].
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; apply Hp.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + destruct p'; try contradiction; rlle_ok.
    + exact I.
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      rlle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                 readback n C (econs vtrue rho) delta w1,
                 readback n C (econs vfalse rho) delta w2 with
           | Some C', Some v1, Some v2 => reflect n C (econs b rho) delta (tif C' e v1 v2)
           | _, _, _ => RBot end)
          (match readback_ty m C (econs vvar0 (renv S rho')) delta',
                 readback m C (econs vtrue rho') delta' w1',
                 readback m C (econs vfalse rho') delta' w2' with
           | Some C', Some v1, Some v2 => reflect m C (econs b' rho') delta' (tif C' e v1 v2)
           | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n C _ delta) eqn:E1; [| exact I].
      destruct (readback n C (econs vtrue rho) delta w1) eqn:E2; [| exact I].
      destruct (readback n C (econs vfalse rho) delta w2) eqn:E3; [| exact I].
      rewrite (Hrt _ _ _ _ _ _
        (env_lle_econs _ _ _ _ (vlle_refl _) (env_lle_renv _ _ _ Hr)) Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_lle_econs _ _ _ _ (vlle_refl _) Hr) Hd Hw1 E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_lle_econs _ _ _ _ (vlle_refl _) Hr) Hd Hw2 E3).
      apply Hre; [apply env_lle_econs |]; assumption. }
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | | | | | | | | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + destruct (b' dvar); try contradiction; rlle_ok.
    + exact I.
  - intros C rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    assert (Hneu : forall e,
      rlle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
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
    { intros e.
      destruct (readback_ty n C _ delta) eqn:E1; [| exact I].
      destruct (readback n C (econs vbase rho) delta wb) eqn:E2; [| exact I].
      destruct (readback n C (econs vloop0 _) _ _) eqn:E3; [| exact I].
      rewrite (Hrt _ _ _ _ _ _
        (env_lle_econs _ _ _ _ (vlle_refl _) (env_lle_renv _ _ _ Hr)) Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_lle_econs _ _ _ _ (vlle_refl _) Hr) Hd Hwb E2).
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ _ _ E3);
        [apply env_lle_econs; [apply vlle_refl | apply env_lle_venv, Hr] | | |].
      - apply dcomp_seq; [apply seq_refl | exact Hd].
      - intros sigma; apply Hpa, Hwl.
      - apply Hre; [apply env_lle_econs |]; assumption. }
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | r r' a t u | | | | |];
      simpl in Hx0.
    + rewrite Hx0; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar) as [| | | | | | r2 r2' a2 t2 u2 | | | | |]; try contradiction.
      destruct Hx0 as (<- & <- & <- & Ht & Hu).
      rewrite (ty_dsubst_ext C _ _ Hd).
      apply Hev; [| apply seq_refl].
      repeat apply env_lle_econs; try assumption.
      intros sigma; simpl; intros s; apply Ht.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + exact I.
  - intros A A' rho rho' delta delta' e HA Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1].
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + destruct (tlle_pi _ _ _ HA) as (A1 & B1 & -> & _ & _); apply rlle_ne_tlle; assumption.
    + destruct (tlle_sigma _ _ _ HA) as (A1 & B1 & -> & _ & _); apply rlle_ne_tlle; assumption.
    + destruct (tlle_path _ _ _ _ HA) as (A1 & -> & _); apply rlle_ne_tlle; assumption.
    + destruct (tlle_glue _ _ _ _ _ HA) as (T1 & B1 & -> & HT & _); simpl.
      rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
        [apply HreL; assumption | apply rlle_ne_tlle; assumption].
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + destruct (tlle_el _ _ HA) as [-> | ->]; simpl.
      * pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |]; simpl in Hc.
        -- rewrite Hc; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); apply Hre; [exact Hr0 | exact Hd0].
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- exact I.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |]; simpl in Hc.
        -- rewrite Hc; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); apply HreL; [apply tlle_lift | exact Hr0 | exact Hd0].
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- exact I.
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + rewrite (tlle_fix _ _ eq_refl HA); rlle_ok.
    + destruct (tlle_sum _ _ _ HA) as (A1 & B1 & -> & _ & _); apply rlle_ne_tlle; assumption.
    + destruct (tlle_id _ _ _ _ HA) as (A1 & -> & _); apply rlle_ne_tlle; assumption.
  - intros a b H; destruct a; simpl in H |- *.
    + subst; rlle_ok.
    + destruct b; try contradiction; destruct H as (HA & Hd & <- & H).
      destruct HA as [-> | ->]; destruct t; simpl; try rlle_ok;
        (apply HreL; [first [apply tlle_refl | apply tlle_lift] | assumption | assumption]).
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; destruct H; assumption.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + exact I.
  - intros a b x y H Hx; destruct a; simpl in H |- *.
    + subst; rlle_ok.
    + destruct b; try contradiction; destruct H as (HA & Hd & <- & H).
      destruct HA as [-> | ->]; destruct t; simpl; try rlle_ok;
        (apply HreL; [first [apply tlle_refl | apply tlle_lift] | apply env_lle_econs; assumption
                     | assumption]).
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; destruct H; assumption.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + exact I.
  - intros a b H; destruct a; simpl in H |- *.
    + subst; rlle_ok.
    + destruct b; try contradiction; destruct H as (HA & Hd & <- & H).
      destruct HA as [-> | ->]; destruct t; simpl; try rlle_ok;
        (rewrite (csubst_ext _ _ c Hd);
         apply HreL; [first [apply tlle_refl | apply tlle_lift] | assumption | assumption]).
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; exact H.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + destruct b; try contradiction; rlle_ok.
    + exact I.
  - intros A A' rho rho' delta delta' v v' x HA Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl in E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact (rnfo_lle _ _ _ (Hv dvar) E).
    + destruct (tlle_pi _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      destruct (readback n B _ delta _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (HrbL _ _ _ _ _ _ _ _ _ HB1 _ Hd _ E1); [| | reflexivity].
      * apply env_lle_econs; [apply HvrL; [exact HA1 | apply env_lle_renv, Hr | exact Hd] |].
        apply env_lle_renv, Hr.
      * intros sigma; apply Hap; [apply rlle_ren, Hv |].
        apply vlle_shift, HvrL; [exact HA1 | apply env_lle_renv, Hr | exact Hd].
    + destruct (tlle_sigma _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      destruct (readback n A rho delta _) eqn:E1; [| discriminate].
      destruct (readback n B _ delta _) eqn:E2; [| discriminate]; injection E as <-.
      unshelve erewrite (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr Hd _ E1); [intros sigma; apply Hfs, Hv |].
      unshelve erewrite (HrbL _ _ _ _ _ _ _ _ _ HB1 _ Hd _ E2); [| | reflexivity].
      * apply env_lle_econs; [intros sigma; apply Hfs, Hv | exact Hr].
      * intros sigma; apply Hsn; [apply Hv |].
        apply vlle_shift; intros s; apply Hfs, Hv.
    + destruct (tlle_path _ _ _ _ HA) as (A1 & -> & HA1); simpl.
      destruct (readback n A _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (HrbL _ _ _ _ _ _ _ _ _ HA1 _ _ _ E1);
        [apply env_lle_venv, Hr | | | reflexivity].
      * intros [| i]; [reflexivity | apply dcomp_seq; [apply seq_refl | exact Hd]].
      * intros sigma; apply Hpa, Hv.
    + destruct (tlle_glue _ _ _ _ _ HA) as (T1 & B1 & -> & HT & HB); simpl.
      rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (HrbL _ _ _ _ _ _ _ _ _ HT Hr Hd Hv E) |].
      destruct (rbsys _ _) eqn:E0; [| discriminate].
      destruct (readback n B _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      rewrite (HrbL _ _ _ _ _ _ _ _ _ HB Hr Hd
        (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) Hv) E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => HrbL _ _ _ _ _ _ _ _ x HT (env_lle_venv _ _ _ Hr)
        (dcomp_seq _ _ _ _ (seq_refl _) Hd) (vlle_shift _ _ _ Hv)) E0).
      reflexivity.
    + rewrite (tlle_fix _ _ eq_refl HA); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | r r' a t u | | | | |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar) as [| | | | | | r2 r2' a2 t2 u2 | | | | |]; try contradiction.
        destruct Hv0 as (<- & <- & <- & Ht & Hu).
        destruct (rsys _ _) eqn:E0; [| discriminate].
        destruct (readback n TS1 rho delta u) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd Hu E1).
        assert (Ht' : vlle t t2) by exact Ht.
        rewrite (rsys_le _ _
          (fun e => readback m TS1 rho' delta' (vshift (face_mgu e) t2))
          (fun e y => Hrb _ _ _ _ _ _ _ y Hr Hd (vlle_shift _ _ _ Ht')) _ E0).
        exact E.
      * discriminate.
    + rewrite (tlle_fix _ _ eq_refl HA); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | A rho0 d0 | | | |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction.
        destruct Hv0 as (<- & Hd0 & Hr0); exact (Hrc _ _ _ _ _ _ _ Hr0 Hd0 E).
      * discriminate.
    + destruct (tlle_el _ _ HA) as [-> | ->]; simpl.
      * pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |];
          simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact (rnfo_lle _ _ _ (Hv dvar) E).
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (Hrb _ _ _ _ _ _ _ _ Hr0 Hd0 Hv E).
        -- discriminate.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |]; simpl in Hc;
          try (destruct (eval m (clift c) rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact (rnfo_lle _ _ _ (Hv dvar) E).
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0).
           exact (HrbL _ _ _ _ _ _ _ _ _ (tlle_lift _) Hr0 Hd0 Hv E).
        -- discriminate.
    + rewrite (tlle_fix _ _ eq_refl HA); exact (rnfo_lle _ _ _ (Hv dvar) E).
    + rewrite (tlle_fix _ _ eq_refl HA); exact (rnfo_lle _ _ _ (Hv dvar) E).
    + rewrite (tlle_fix _ _ eq_refl HA); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | | | | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      rewrite Hv0; exact E.
    + destruct (tlle_sum _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | A0 r0 d0 e | | | | | | | a0 | a0 | |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (_ & _ & <- & _); exact E.
      * destruct (v' dvar); try contradiction.
        destruct (readback n A rho delta (vout v)) eqn:E1; [| discriminate].
        rewrite (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr Hd (ord_out rlle_order _ _ Hv) E1); exact E.
      * destruct (v' dvar); try contradiction.
        destruct (readback n B rho delta (vout v)) eqn:E1; [| discriminate].
        rewrite (HrbL _ _ _ _ _ _ _ _ _ HB1 Hr Hd (ord_out rlle_order _ _ Hv) E1); exact E.
    + destruct (tlle_id _ _ _ _ HA) as (A1 & -> & HA1); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | A0 r0 d0 e | | | | | | | | | c p |];
        simpl in Hv0; rb_other (v' dvar) E; try discriminate.
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (_ & _ & <- & _); exact E.
      * destruct (v' dvar); try contradiction; destruct Hv0 as (<- & _).
        destruct (readback n (TPath (ty_dshift A) a0 a1) rho delta (vidpath v)) eqn:E1;
          [| discriminate].
        rewrite (HrbL _ _ _ _ _ _ _ _ _ (tlle_path_dshift _ _ a0 a1 HA1) Hr Hd (ord_idpath rlle_order _ _ Hv) E1); exact E.
  - intros A A' rho rho' delta delta' X HA Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl in E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + destruct (tlle_pi _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (HrtL _ _ _ _ _ _ _ HA1 Hr Hd E1).
      unshelve erewrite (HrtL _ _ _ _ _ _ _ HB1 _ Hd E2); [| exact E].
      apply env_lle_econs; [apply HvrL; [exact HA1 | apply env_lle_renv, Hr | exact Hd] |].
      apply env_lle_renv, Hr.
    + destruct (tlle_sigma _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (HrtL _ _ _ _ _ _ _ HA1 Hr Hd E1).
      unshelve erewrite (HrtL _ _ _ _ _ _ _ HB1 _ Hd E2); [| exact E].
      apply env_lle_econs; [apply HvrL; [exact HA1 | apply env_lle_renv, Hr | exact Hd] |].
      apply env_lle_renv, Hr.
    + destruct (tlle_path _ _ _ _ HA) as (A1 & -> & HA1); simpl.
      destruct (readback_ty n A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (HrtL _ _ _ _ _ _ _ HA1 (env_lle_venv _ _ _ Hr) Hs E1).
      rewrite (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + destruct (tlle_glue _ _ _ _ _ HA) as (T1 & B1 & -> & HT & HB); simpl.
      rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (HrtL _ _ _ _ _ _ _ HT Hr Hd E) |].
      destruct (rbsys_ty _ _) eqn:E0; [| discriminate].
      destruct (rbsys _ _) eqn:E2; [| discriminate].
      destruct (readback_ty n B _ _) eqn:E1; [| discriminate].
      pose proof (fun e => env_lle_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (HrtL _ _ _ _ _ _ _ HB Hr Hd E1).
      rewrite (rbsys_ty_mono _ _ _ _ (fun e x => HrtL _ _ _ _ _ _ x HT (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => HrbL _ _ _ _ _ _ _ _ x (tlle_glue_equiv _ _ _ _ _ _ HA)
        (Hr' e) (Hd' e) (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + destruct (tlle_el _ _ HA) as [-> | ->]; simpl.
      * pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |];
          simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact E.
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (Hrt _ _ _ _ _ _ Hr0 Hd0 E).
        -- discriminate.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 | | | |]; simpl in Hc;
          try (destruct (eval m (clift c) rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact E.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (HrtL _ _ _ _ _ _ _ (tlle_lift _) Hr0 Hd0 E).
        -- discriminate.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + rewrite (tlle_fix _ _ eq_refl HA); exact E.
    + destruct (tlle_sum _ _ _ HA) as (A1 & B1 & -> & HA1 & HB1); simpl.
      destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B rho delta) eqn:E2; [| discriminate].
      rewrite (HrtL _ _ _ _ _ _ _ HA1 Hr Hd E1), (HrtL _ _ _ _ _ _ _ HB1 Hr Hd E2); exact E.
    + destruct (tlle_id _ _ _ _ HA) as (A1 & -> & HA1); simpl.
      destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback n A rho delta (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho delta (eval n a1 rho delta)) eqn:E3; [| discriminate].
      rewrite (HrtL _ _ _ _ _ _ _ HA1 Hr Hd E1),
        (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr Hd (Hev _ _ _ _ _ Hr Hd) E2),
        (HrbL _ _ _ _ _ _ _ _ _ HA1 Hr Hd (Hev _ _ _ _ _ Hr Hd) E3); exact E.
  - intros l A rho rho' delta delta' x Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c | | | | A B | A a0 a1]; simpl in E |- *.
    + exact E.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_lle_econs; [apply Hvr; [apply env_lle_renv, Hr | exact Hd] |].
      apply env_lle_renv, Hr.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_lle_econs; [apply Hvr; [apply env_lle_renv, Hr | exact Hd] |].
      apply env_lle_renv, Hr.
    + destruct (readback_code n l A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrc _ _ _ _ _ _ _ (env_lle_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ c Hd) in E; destruct (decide _ _);
        [exact (Hrc _ _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys (fun e => readback_code _ _ _ _ _) _) eqn:E0; [| discriminate].
      destruct (rbsys (fun e => readback _ _ _ _ _) _) eqn:E2; [| discriminate].
      destruct (readback_code n l B rho delta) eqn:E1; [| discriminate].
      pose proof (fun e => env_lle_venv (face_mgu e) _ _ Hr) as Hr'.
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


(** * Components

    The components of [lift_fuel_mono], stated once, so that a conjunct
    added to it changes this file only. *)

Corollary eval_lle n m t rho rho' delta delta' : 2 * n <= m -> env_lle rho rho' ->
  seq delta delta' -> vlle (eval n t rho delta) (eval m t rho' delta').
Proof. intros Hl; apply (proj1 (lift_fuel_mono n m Hl)). Qed.

Corollary reflect_lle n m A A' rho rho' delta delta' e : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> seq delta delta' ->
  rlle (reflect n A rho delta e) (reflect m A' rho' delta' e).
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary readback_lle n m A A' rho rho' delta delta' v v' x : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> seq delta delta' -> vlle v v' ->
  readback n A rho delta v = Some x -> readback m A' rho' delta' v' = Some x.
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

(** * Examples *)

(** A value read back at the decoding of a code reads back alike at
    the decoding of its lift, with twice the fuel. *)
Example readback_el_lift n a rho delta v x :
  readback n (TEl a) rho delta v = Some x -> readback (2 * n) (TEl (clift a)) rho delta v = Some x.
Proof.
  apply (readback_lle n (2 * n) (TEl a)); [reflexivity | apply tlle_lift | apply env_lle_refl
                                         | apply seq_refl | apply vlle_refl].
Qed.
