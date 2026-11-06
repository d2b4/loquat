(** Monotonicity of C4's evaluation in the lift order of LiftOrder.v
    (C4's Norm, part (n3d8e6b2c), docs/plans/c4-norm.md): evaluation,
    its composition at a decoding, [unglue], application, [if],
    [s1ind], the projections and readback of codes, from readings,
    environments and stages below to readings above in the lift order,
    and reflection, readback and readback of types at a type on the
    left and the same type or its lift ([ty_lift]) on the right, from
    the fuel [n] to any fuel from [2n]. Readback at a decoding and at
    its lift gives the same normal form, as in the example at the end.

    Source: Written here, following C4's Fuel.v, whose [fuel_mono] it
    restates case by case in the lift order. Departures: a lift on the
    right reaches [TEl (clift c)] where the left reaches [TEl c], and
    evaluating [clift c] costs one step more than [c], once for each
    step of the left, so the fuel on the right is at least twice that
    on the left (the decision of 2026-11-01 on the route of (n3d8e6b2),
    docs/process/decisions.md); the reading of [clift c] is [rlift] of
    [c]'s, whose decoding is the lift of [c]'s ([Hevl] below). C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Fuel, CartesianUniverses.LiftOrder,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.Equivalences, CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Import SyntaxLaws Equivalences.
From Loquat.CartesianUniverses Require Export Fuel LiftOrder.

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

Theorem lift_fuel_mono n : forall m, 2 * n <= m ->
  (forall t rho rho' delta delta', env_lle rho rho' -> seq delta delta' ->
     vlle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall ca ca' c rho rho' d d' r r' a T T' w w', rlle ca ca' -> env_lle rho rho' ->
     seq d d' -> vlle T T' -> vlle w w' ->
     rlle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w')) /\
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
    as (Hev & Hce & Hun & Hap & Hpa & Hif & Hs1 & HreL & Hfs & Hsn & Hug & HrbL & HrtL & Hrc).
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
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]].
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                  | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                  | a];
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
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu] |].
        apply rlle_stuck; [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu] |].
        apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _); apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu] |].
        simpl; repeat split; intros s;
          [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu] | apply Hev; assumption].
      * apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu] |].
        apply Hce; [apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu]
                   | apply env_lle_venv, Hr | exact Hsd
                   | apply Hev; [apply env_lle_venv, env_lle_venv, Hr | exact Hu]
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
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _); [apply Hev; assumption | apply vlle_code; assumption].
    + apply rlle_lift, Hev; assumption.
  - intros ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | | | | | | | A rho0 d0 |]; simpl in Hca |- *.
    + subst ca'.
      destruct (rsys _ _) eqn:E0; [| exact I].
      destruct (readback n (TEl c) rho _ w) eqn:E1; [| exact I].
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) Hw E1).
      erewrite (rsys_le _ _ _ _ (fun e' y => Hrb _ _ _ _ _ _ _ y
        (env_lle_venv _ _ _ (env_lle_venv _ _ _ Hr))
        (dcomp_seq _ _ _ _ (seq_refl _) (dup_ext _ _ Hd)) (vlle_shift _ _ _ HT)) E0).
      apply Hre; [exact Hr | exact (dscons_seq _ _ _ Hd)].
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca'; try contradiction; rlle_ok.
    + destruct ca' as [| | | | | | | A' rho0' d0' |]; try contradiction.
      destruct Hca as (<- & Hd0 & Hr0).
      rewrite (ty_dsubst_ext A _ _ Hd0).
      apply Hev; [| apply seq_refl].
      apply env_lle_econs; [exact Hw |]; apply env_lle_econs; [apply vlle_vtube, HT |].
      intros k; apply vlle_vtube, Hev; [exact Hr0 | apply seq_refl].
    + exact I.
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
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | | | | | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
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
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | r r' a t u | |];
      simpl in Hx0.
    + rewrite Hx0; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + destruct (x' dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; try contradiction.
      destruct Hx0 as (<- & <- & <- & Ht & Hu).
      rewrite (ty_dsubst_ext C _ _ Hd).
      apply Hev; [| apply seq_refl].
      repeat apply env_lle_econs; try assumption.
      intros sigma; simpl; intros s; apply Ht.
    + destruct (x' dvar); try contradiction; rlle_ok.
    + exact I.
  - intros A A' rho rho' delta delta' e HA Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c].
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
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc.
        -- rewrite Hc; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); apply Hre; [exact Hr0 | exact Hd0].
        -- exact I.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc.
        -- rewrite Hc; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction; rlle_ok.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); apply HreL; [apply tlle_lift | exact Hr0 | exact Hd0].
        -- exact I.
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
    + exact I.
  - intros A A' rho rho' delta delta' v v' x HA Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E.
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
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | r r' a t u | |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; try contradiction.
        destruct Hv0 as (<- & <- & <- & Ht & Hu).
        destruct (rsys _ _) eqn:E0; [| discriminate].
        destruct (readback n TS1 rho delta u) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd Hu E1).
        assert (Ht' : vlle t t2) by exact Ht.
        rewrite (rsys_le _ _
          (fun e => readback m TS1 rho' delta' (vshift (dup (face_mgu e)) t2)) _
          (fun e y => Hrb _ _ _ _ _ _ _ y Hr Hd (vlle_shift _ _ _ Ht')) E0).
        exact E.
      * discriminate.
    + rewrite (tlle_fix _ _ eq_refl HA); simpl.
      pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | A rho0 d0 |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction.
        destruct Hv0 as (<- & Hd0 & Hr0); exact (Hrc _ _ _ _ _ _ _ Hr0 Hd0 E).
      * discriminate.
    + destruct (tlle_el _ _ HA) as [-> | ->]; simpl.
      * pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |];
          simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact (rnfo_lle _ _ _ (Hv dvar) E).
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (Hrb _ _ _ _ _ _ _ _ Hr0 Hd0 Hv E).
        -- discriminate.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc;
          try (destruct (eval m (clift c) rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact (rnfo_lle _ _ _ (Hv dvar) E).
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0).
           exact (HrbL _ _ _ _ _ _ _ _ _ (tlle_lift _) Hr0 Hd0 Hv E).
        -- discriminate.
  - intros A A' rho rho' delta delta' X HA Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E.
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
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |];
          simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact E.
        -- destruct (eval m c rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (Hrt _ _ _ _ _ _ Hr0 Hd0 E).
        -- discriminate.
      * pose proof (Hevl c rho rho' delta delta' Hr Hd dvar) as Hc; cbv beta in Hc.
        destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc;
          try (destruct (eval m (clift c) rho' delta' dvar); try contradiction; exact E).
        -- rewrite Hc; exact E.
        -- destruct (eval m (clift c) rho' delta' dvar); try contradiction.
           destruct Hc as (<- & Hd0 & Hr0); exact (HrtL _ _ _ _ _ _ _ (tlle_lift _) Hr0 Hd0 E).
        -- discriminate.
  - intros l A rho rho' delta delta' x Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c]; simpl in E |- *.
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
Qed.


(** * Components

    The components of [fuel_mono], stated once, so that a conjunct
    added to it changes this file only. *)

(** * Components *)

Corollary eval_lle n m t rho rho' delta delta' : 2 * n <= m -> env_lle rho rho' ->
  seq delta delta' -> vlle (eval n t rho delta) (eval m t rho' delta').
Proof. intros Hl; apply (proj1 (lift_fuel_mono n m Hl)). Qed.

Corollary vapp_lle n m f f' a a' : 2 * n <= m -> rlle f f' -> vlle a a' ->
  rlle (vapp n f a) (vapp m f' a').
Proof. intros Hl; destruct (lift_fuel_mono n m Hl) as (_ & _ & _ & H & _); apply H. Qed.

Corollary reflect_lle n m A A' rho rho' delta delta' e : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> seq delta delta' ->
  rlle (reflect n A rho delta e) (reflect m A' rho' delta' e).
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary vreflect_lle n m A A' rho rho' delta e : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> vlle (vreflect n A rho delta e) (vreflect m A' rho' delta e).
Proof.
  intros Hl HA Hr sigma; apply reflect_lle;
    [exact Hl | exact HA | apply env_lle_venv, Hr | apply seq_refl].
Qed.

Corollary readback_lle n m A A' rho rho' delta delta' v v' x : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> seq delta delta' -> vlle v v' ->
  readback n A rho delta v = Some x -> readback m A' rho' delta' v' = Some x.
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary readback_ty_lle n m A A' rho rho' delta delta' X : 2 * n <= m -> tlle A A' ->
  env_lle rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A' rho' delta' = Some X.
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary readback_code_lle n m l A rho rho' delta delta' x : 2 * n <= m ->
  env_lle rho rho' -> seq delta delta' ->
  readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x.
Proof.
  intros Hl; destruct (lift_fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); apply H.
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
