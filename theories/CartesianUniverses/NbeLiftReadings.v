(** The readings of a lifted code in C4's completeness model (C4's
    Norm, part (n3d8e6b1), docs/plans/c4-norm.md): from one fuel later,
    the lift of a code [t] reads the lift of each code [t] reads
    (Domain.v's [ty_lift]), at a pointwise equal stage and a cofinal
    environment, and [clift e] for each neutral [e] it reads; and so,
    for a flag [b], does [t] lifted or not.

    Source: Written here. C3 (CartesianCircle) has no universes. The
    lift of a code computes cofinally the lift of its readings one fuel
    later ([ccof_clift]), and the code readings move along the
    cofinal order (NbeCofReadings.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerIrrel, CartesianUniverses.NbeCofReadings,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia Bool.
From Loquat.CartesianUniverses Require Export NbePerIrrel NbeCofReadings.

(** * The lift of a computation *)

Lemma eval_clift n a rho delta :
  eval (S n) (clift a) rho delta = fun sigma => rlift (eval n a rho delta sigma).
Proof. reflexivity. Qed.

(** The lift of each reading of [c], one fuel later. *)
Definition clc (c : comp) : comp :=
  fun m => match m with 0 => vbot | S n => fun sigma => rlift (c n sigma) end.

(** The lift of a code computes, cofinally, the lift of its readings. *)
Lemma ccof_clift t rho delta : cereg rho -> ccof (ceval (clift t) rho delta) (clc (ceval t rho delta)).
Proof.
  intros G; split; intros [| m].
  - exists 0; intros s; exact I.
  - exists (S (S m)); intros s; cbn [clc]; unfold ceval; rewrite eval_clift.
    apply rle_lift, eval_le; [lia | apply env_le_refl].
  - exists 0; intros s; exact I.
  - exists (S m); intros s; cbn [clc]; unfold ceval; rewrite eval_clift; apply rle_lift, eval_le; [lia |].
    intros k; apply (cereg_mono _ G); lia.
Qed.

Lemma ccode_clc c sigma A1 d1 :
  ccode (clc c) sigma A1 d1 <-> exists A, A1 = ty_lift A /\ ccode c sigma A d1.
Proof.
  split.
  - intros ([| m] & r & E); [discriminate |]; cbn in E.
    destruct (c m sigma) eqn:Ec; try discriminate.
    injection E as <- <- <-; eexists; split; [reflexivity | exists m; eexists; exact Ec].
  - intros (A & -> & m & r & E); exists (S m), r; cbn; rewrite E; reflexivity.
Qed.

Lemma ccne_clc c sigma e : ccne c sigma e -> ccne (clc c) sigma (clift e).
Proof. intros (m & E); exists (S m); cbn; rewrite E; reflexivity. Qed.

Lemma cenv_cof_clc c sigma : cenv_cof (ccode_env (clc c) sigma) (ccode_env c sigma).
Proof.
  split; intros [| m].
  - exists 0; intros k s; exact I.
  - exists m; intros k s; unfold cat, ccode_env; cbn; destruct (c m sigma); apply rle_refl.
  - exists 1; intros k s; unfold cat, ccode_env; cbn; destruct (c 0 sigma); apply rle_refl.
  - exists (S (S m)); intros k s; unfold cat, ccode_env; cbn; destruct (c (S m) sigma); apply rle_refl.
Qed.

Lemma cenv_cof_trans rho rho' rho'' : cenv_cof rho rho' -> cenv_cof rho' rho'' -> cenv_cof rho rho''.
Proof.
  intros [L1 L2] [L3 L4]; split; intros m.
  - destruct (L1 m) as (m1 & H1), (L3 m1) as (m2 & H2); exists m2; exact (env_le_trans _ _ _ H1 H2).
  - destruct (L4 m) as (m1 & H1), (L2 m1) as (m2 & H2); exists m2; exact (env_le_trans _ _ _ H1 H2).
Qed.

(** * The readings of a lifted code *)

Section Lifted.

Variables (t : tm) (rho : cenv) (delta : stage).
Hypothesis G : cereg rho.
Let c := ceval t rho delta.
Let cl := ceval (clift t) rho delta.

Lemma ccode_lift_r sigma A d : ccode c sigma A d -> exists d', ccode cl sigma (ty_lift A) d' /\ seq d d'.
Proof.
  intros K; apply (ccode_cle _ _ _ _ _ (proj2 (ccof_clift t rho delta G))), ccode_clc.
  exists A; split; [reflexivity | exact K].
Qed.

Lemma ccode_lift_l sigma A1 d1 : ccode cl sigma A1 d1 ->
  exists A d, A1 = ty_lift A /\ ccode c sigma A d /\ seq d1 d.
Proof.
  intros K; destruct (ccode_cle _ _ _ _ _ (proj1 (ccof_clift t rho delta G)) K) as (d & K' & S).
  destruct (proj1 (ccode_clc _ _ _ _) K') as (A & -> & K2); exists A, d; split; [reflexivity | split; assumption].
Qed.

Lemma ccne_lift sigma e : ccne c sigma e -> ccne cl sigma (clift e).
Proof. intros K; apply (ccne_cle _ _ _ _ (proj2 (ccof_clift t rho delta G))), ccne_clc, K. Qed.

Lemma ccne_lift_code sigma e1 A d : ccne cl sigma e1 -> ~ ccode c sigma A d.
Proof.
  intros K K'; destruct (ccode_lift_r _ _ _ K') as (d' & K2 & _).
  exact (ccne_ccode _ _ _ _ _ (creg_mono _ (creg_eval _ _ _ G)) K K2).
Qed.

Lemma cenv_cof_lift sigma : cenv_cof (ccode_env cl sigma) (ccode_env c sigma).
Proof. apply (cenv_cof_trans _ _ _ (cenv_cof_code _ _ sigma (ccof_clift t rho delta G))), cenv_cof_clc. Qed.

End Lifted.

(** * Lifting or not *)

Definition tlift (b : bool) (t : tm) : tm := if b then clift t else t.
Definition liftb (b : bool) (A : ty) : ty := if b then ty_lift A else A.

Lemma unlift_tlift b e : unlift (tlift b e) = unlift e.
Proof. destruct b; reflexivity. Qed.

Lemma liftb_bool b : liftb b TBool = TBool.
Proof. destruct b; reflexivity. Qed.
Lemma liftb_s1 b : liftb b TS1 = TS1.
Proof. destruct b; reflexivity. Qed.
Lemma liftb_U b j : liftb b (TU j) = TU j.
Proof. destruct b; reflexivity. Qed.
Lemma liftb_pi b A B : liftb b (TPi A B) = TPi (liftb b A) (liftb b B).
Proof. destruct b; reflexivity. Qed.
Lemma liftb_sigma b A B : liftb b (TSigma A B) = TSigma (liftb b A) (liftb b B).
Proof. destruct b; reflexivity. Qed.
Lemma liftb_path b A a0 a1 : liftb b (TPath A a0 a1) = TPath (liftb b A) a0 a1.
Proof. destruct b; reflexivity. Qed.
Lemma liftb_glue b a T f B : liftb b (TGlue a T f B) = TGlue a (liftb b T) f (liftb b B).
Proof. destruct b; reflexivity. Qed.
Lemma liftb_el b t : liftb b (TEl t) = TEl (tlift b t).
Proof. destruct b; reflexivity. Qed.

(** Lifting keeps a decoding at its head. *)
Lemma chead_liftb b A d : chead A d -> chead (liftb b A) d.
Proof. destruct b, A; cbn [liftb ty_lift chead]; tauto. Qed.

Section LiftedB.

Variables (b : bool) (t : tm) (rho : cenv) (delta : stage).
Hypothesis G : cereg rho.
Let c := ceval t rho delta.
Let cb := ceval (tlift b t) rho delta.

Lemma ccode_liftb_r sigma A d : ccode c sigma A d -> exists d', ccode cb sigma (liftb b A) d' /\ seq d d'.
Proof. destruct b; [apply ccode_lift_r, G | intros K; exists d; split; [exact K | apply seq_refl]]. Qed.

Lemma ccode_liftb_l sigma A1 d1 : ccode cb sigma A1 d1 ->
  exists A d, A1 = liftb b A /\ ccode c sigma A d /\ seq d1 d.
Proof.
  destruct b; [apply ccode_lift_l, G |].
  intros K; exists A1, d1; split; [reflexivity | split; [exact K | apply seq_refl]].
Qed.

Lemma ccne_liftb sigma e : ccne c sigma e -> ccne cb sigma (tlift b e).
Proof. destruct b; [apply ccne_lift, G | intros K; exact K]. Qed.

Lemma ccne_liftb_code sigma e1 A d : ccne cb sigma e1 -> ~ ccode c sigma A d.
Proof.
  destruct b; [apply ccne_lift_code, G |].
  intros K; apply (ccne_ccode _ _ _ _ _ (creg_mono _ (creg_eval _ _ _ G)) K).
Qed.

Lemma cread_liftb sigma : cread c sigma -> cread cb sigma.
Proof.
  intros [(B & e & K) | (x & K)]; [left | right; exists (tlift b x); apply ccne_liftb, K].
  destruct (ccode_liftb_r _ _ _ K) as (e' & K' & _); exists (liftb b B), e'; exact K'.
Qed.

Lemma ccodes_liftb : ccodes c -> ccodes cb.
Proof.
  intros [(A & d & K) H]; split.
  - destruct (ccode_liftb_r _ _ _ K) as (d' & K' & _); exists (liftb b A), d'; exact K'.
  - intros sigma; destruct (H sigma) as [(B & e & K1) | (x & K1)];
      [left | right; exists (tlift b x); apply ccne_liftb, K1].
    destruct (ccode_liftb_r _ _ _ K1) as (e' & K' & _); exists (liftb b B), e'; exact K'.
Qed.

Lemma cheads_liftb : cheads c -> cheads cb.
Proof.
  intros H sigma A1 d1 K; destruct (ccode_liftb_l _ _ _ K) as (A & d & -> & K1 & S1).
  exact (chead_seq _ _ _ (seq_sym _ _ S1) (chead_liftb b _ _ (H _ _ _ K1))).
Qed.

(** Where [t] reads a neutral or a code, its lift reads a neutral just
    where it does. *)
Lemma ccne_liftb_iff sigma : ((exists e, ccne c sigma e) \/ (exists A d, ccode c sigma A d)) ->
  ((exists e, ccne cb sigma e) <-> (exists e, ccne c sigma e)).
Proof.
  intros [(e & K) | (A & d & K)]; split; intros (e1 & K1).
  - exists e; exact K.
  - exists (tlift b e1); apply ccne_liftb, K1.
  - destruct (ccne_liftb_code _ _ _ _ K1 K).
  - exists (tlift b e1); apply ccne_liftb, K1.
Qed.

(** Where the lift of a term that meets [ccodes] reads a neutral, the
    term reads one. *)
Lemma ccne_liftb_back sigma e1 : ccodes c -> ccne cb sigma e1 -> exists e, ccne c sigma e.
Proof.
  intros [_ H] K; apply (proj1 (ccne_liftb_iff sigma ltac:(destruct (H sigma); [right | left]; assumption))).
  exists e1; exact K.
Qed.

Lemma ccode_liftb_iff sigma : (exists A d, ccode cb sigma A d) <-> (exists A d, ccode c sigma A d).
Proof.
  split; intros (A & d & K).
  - destruct (ccode_liftb_l _ _ _ K) as (A0 & d0 & _ & K0 & _); exists A0, d0; exact K0.
  - destruct (ccode_liftb_r _ _ _ K) as (d0 & K0 & _); exists (liftb b A), d0; exact K0.
Qed.

Lemma cenv_cof_liftb sigma : cenv_cof (ccode_env c sigma) (ccode_env cb sigma).
Proof. destruct b; [apply cenv_cof_sym, cenv_cof_lift, G | apply cenv_cof_refl]. Qed.

End LiftedB.

Lemma lhead_liftb b A rho delta : cereg rho -> lhead A rho delta -> lhead (liftb b A) rho delta.
Proof.
  intros G; destruct b; [| exact (fun H => H)]; destruct A; cbn; try (intros; exact I); try exact (fun H => H).
  intros H A1 d1 K; destruct (ccode_lift_l _ _ _ G _ _ _ K) as (A0 & d0 & _ & K0 & _); exact (H _ _ K0).
Qed.
