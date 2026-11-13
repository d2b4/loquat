(** The stuck reading of a composition at the natural numbers in C5's
    completeness model. [rcom_nat] reads a numeral's constructor where
    the base and every branch at a consistent clause of the
    cofibration have it, recursively, and a neutral [com] below; so it
    reads something where its branches do ([rcom_nat_some]), what it
    reads has at most the constructors its base and every branch share
    ([rcom_nat_shape]) and at least those ([rcom_nat_keep]), and it
    reads alike from branches that agree at the consistent clauses
    ([rcom_nat_ext_ok]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComStage.v and NbeComRead.v,
    the stuck reading at [bool], whose [rstuck] reads a boolean where
    its base and its tube agree on one; at [nat] they agree on a
    numeral's constructors up to some depth, and C5's [nat_rel] asks
    only that later stages keep them ([nsame]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComRead.
Import ListNotations.

(** * Shapes of numerals *)

Lemma nsame_refl u : nsame u u.
Proof.
  induction u; cbn [nsame]; try exact I; [reflexivity |].
  exists u; split; [reflexivity | exact IHu].
Qed.

Lemma nsame_trans u v w : nsame u v -> nsame v w -> nsame u w.
Proof.
  revert v w; induction u; intros v w H1 H2; cbn [nsame] in *; try exact I.
  - subst v; exact H2.
  - destruct H1 as (v' & -> & H1); destruct H2 as (w' & -> & H2).
    exists w'; split; [reflexivity | exact (IHu _ _ H1 H2)].
Qed.

(** * The stuck reading at [nat] *)

Lemma rcom_stuck_nsame A r r' a f b x y : rcom_stuck A r r' a f b = Some x -> nsame x y.
Proof. unfold rcom_stuck; destruct (rsys _ _); intros E; [injection E as <-; exact I | discriminate]. Qed.

Lemma sys_forall_some Cs f p : sys_forall Cs f p = true ->
  forall C, In C Cs -> clause_ok C = true -> exists y, f C = Some y /\ p y = true.
Proof.
  unfold sys_forall; rewrite forallb_forall; intros H C HC Ok; specialize (H C HC); rewrite Ok in H.
  destruct (f C) as [y |]; [eauto | discriminate].
Qed.

Lemma sys_forall_intro Cs f p :
  (forall C, In C Cs -> clause_ok C = true -> exists y, f C = Some y /\ p y = true) ->
  sys_forall Cs f p = true.
Proof.
  intros H; unfold sys_forall; apply forallb_forall; intros C HC.
  destruct (clause_ok C) eqn:Ok; [| reflexivity].
  destruct (H C HC Ok) as (y & -> & Hy); exact Hy.
Qed.

Lemma rsys_some_defined Cs f T : rsys Cs f = Some T ->
  forall C, In C Cs -> clause_ok C = true -> f C <> None.
Proof.
  revert T; induction Cs as [| C0 Cs IH]; intros T; cbn [rsys]; [intros _ _ [] |].
  destruct (clause_ok C0) eqn:Ok0; [destruct (f C0) eqn:E0 |]; destruct (rsys Cs f) eqn:E1;
    intros E; try discriminate;
    intros C [<- | HC] Ok; try congruence; exact (IH _ eq_refl C HC Ok).
Qed.

(** A composition at [nat] that reads something has every branch at a
    consistent clause. *)
Lemma rcom_nat_defined r r' a f b x : rcom_nat r r' a f b = Some x ->
  forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None.
Proof.
  assert (S : forall p, sys_forall (stuck_clauses a) f p = true ->
            forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None)
    by (intros p H C HC Ok; destruct (sys_forall_some _ _ _ H C HC Ok) as (y & E & _); congruence).
  assert (R : forall A b0 x0, rcom_stuck A r r' a f b0 = Some x0 ->
            forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None).
  { intros A b0 x0; unfold rcom_stuck; destruct (rsys _ f) eqn:E;
      [intros _; exact (rsys_some_defined _ _ _ E) | discriminate]. }
  destruct b; cbn [rcom_nat]; intros E; try exact (R _ _ _ E).
  - destruct (sys_forall _ f is_zero) eqn:Z; [exact (S _ Z) | exact (R _ _ _ E)].
  - destruct (sys_forall _ f is_succb) eqn:Z; [exact (S _ Z) | exact (R _ _ _ E)].
Qed.

(** It reads something when its branches at the consistent clauses
    do. *)
Lemma rcom_nat_some r r' a b : forall f,
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None) ->
  exists x, rcom_nat r r' a f b = Some x.
Proof.
  induction b; intros f H;
    assert (R : forall A b0, exists x, rcom_stuck A r r' a f b0 = Some x)
      by (intros A b0; unfold rcom_stuck; destruct (rsys_defined _ _ H) as (T & ->); eexists; reflexivity);
    cbn [rcom_nat]; try apply R.
  - destruct (sys_forall _ f is_zero); [eexists; reflexivity | apply R].
  - destruct (sys_forall _ f is_succb); [| apply R].
    destruct (IHb (fun C => option_map npred (f C))) as (u & ->); [| eexists; reflexivity].
    intros C HC Ok; specialize (H C HC Ok); destruct (f C); [discriminate | contradiction].
Qed.

(** It reads alike from branches that agree at the consistent
    clauses. *)
Lemma rcom_nat_ext_ok r r' a b : forall f g,
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C = g C) ->
  rcom_nat r r' a f b = rcom_nat r r' a g b.
Proof.
  induction b; intros f g H;
    assert (R : forall A b0, rcom_stuck A r r' a f b0 = rcom_stuck A r r' a g b0)
      by (intros A b0; unfold rcom_stuck; rewrite (rsys_ext_ok _ _ _ H); reflexivity);
    cbn [rcom_nat]; try apply R.
  - rewrite (sys_forall_ext_ok _ _ _ _ H), R; reflexivity.
  - rewrite (sys_forall_ext_ok _ _ _ _ H), R.
    rewrite (IHb (fun C => option_map npred (f C)) (fun C => option_map npred (g C))); [reflexivity |].
    intros C HC Ok; rewrite (H C HC Ok); reflexivity.
Qed.

(** It reads cofibrations with one canonical form alike. *)
Lemma rcom_nat_canon r r' a a' b : ccanon a = ccanon a' ->
  forall f, rcom_nat r r' a f b = rcom_nat r r' a' f b.
Proof.
  intros E; induction b; intros f; cbn [rcom_nat]; unfold rcom_stuck; rewrite ?E; try reflexivity.
  rewrite IHb; reflexivity.
Qed.

(** The constructors of what it reads are those of its base and of
    every branch. *)
Lemma rcom_nat_shape r r' a b : forall f x, rcom_nat r r' a f b = Some x ->
  nsame x b /\
  forall C y, In C (stuck_clauses a) -> clause_ok C = true -> f C = Some y -> nsame x y.
Proof.
  induction b; intros f x E; cbn [rcom_nat] in E;
    try (split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E).
  - destruct (sys_forall _ f is_zero) eqn:Z;
      [| split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E].
    injection E as <-; split; [reflexivity |]; intros C y HC Ok Ey.
    destruct (sys_forall_some _ _ _ Z C HC Ok) as (y' & Ey' & Hz); rewrite Ey in Ey'.
    injection Ey' as <-; destruct y; try discriminate; reflexivity.
  - destruct (sys_forall _ f is_succb) eqn:Z;
      [| split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E].
    destruct (rcom_nat r r' a (fun C => option_map npred (f C)) b) as [u |] eqn:Eu; [| discriminate].
    injection E as <-; destruct (IHb _ _ Eu) as (H1 & H2).
    split; [exists b; split; [reflexivity | exact H1] |]; intros C y HC Ok Ey.
    destruct (sys_forall_some _ _ _ Z C HC Ok) as (y' & Ey' & Hz); rewrite Ey in Ey'.
    injection Ey' as <-; destruct y as [] eqn:Hy; try discriminate.
    lazymatch goal with |- nsame _ (tsucc ?y0) =>
      exists y0; split; [reflexivity | apply (H2 C y0 HC Ok); rewrite Ey; reflexivity] end.
Qed.

(** Where its base and every branch have the constructors of [x], so
    does what it reads. *)
Lemma rcom_nat_keep r r' a x : forall f b x', nsame x b ->
  (forall C y, In C (stuck_clauses a) -> clause_ok C = true -> f C = Some y -> nsame x y) ->
  rcom_nat r r' a f b = Some x' -> nsame x x'.
Proof.
  induction x; intros f b x' Hb Hf E; cbn [nsame]; try exact I;
    pose proof (rcom_nat_defined _ _ _ _ _ _ E) as D.
  - cbn [nsame] in Hb; subst b; cbn [rcom_nat] in E.
    rewrite (sys_forall_intro _ f is_zero) in E; [injection E as <-; reflexivity |].
    intros C HC Ok; destruct (f C) as [y |] eqn:Ey; [| exfalso; exact (D C HC Ok Ey)].
    pose proof (Hf C y HC Ok Ey) as Hy; cbn [nsame] in Hy; subst y.
    exists tzero; split; reflexivity.
  - destruct Hb as (b' & -> & Hb); cbn [rcom_nat] in E.
    rewrite (sys_forall_intro _ f is_succb) in E.
    + destruct (rcom_nat r r' a (fun C => option_map npred (f C)) b') as [u |] eqn:Eu;
        [| discriminate].
      injection E as <-; exists u; split; [reflexivity |].
      refine (IHx _ _ _ Hb _ Eu).
      intros C y HC Ok Ey; destruct (f C) as [z |] eqn:Ez; [| discriminate].
      cbn [option_map] in Ey; injection Ey as <-.
      destruct (Hf C z HC Ok Ez) as (z' & -> & Hz); exact Hz.
    + intros C HC Ok; destruct (f C) as [y |] eqn:Ey; [| exfalso; exact (D C HC Ok Ey)].
      exists y; split; [reflexivity |].
      destruct (Hf C y HC Ok Ey) as (y' & -> & _); reflexivity.
Qed.

(** * The stuck composition *)

Lemma eval_com_nat n r r' a t b rho delta sigma :
  eval (S n) (com TNat r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else rstuck_nat (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta sigma).
Proof. reflexivity. Qed.

Lemma rstuck_nat_nf r r' a t b : rstuck_nat r r' a t b = RBot \/ exists x, rstuck_nat r r' a t b = RNf x.
Proof.
  unfold rstuck_nat; destruct (rnfo b); [| left; reflexivity].
  destruct (rcom_nat _ _ _ _ _); [right; eexists | left]; reflexivity.
Qed.

Lemma rstuck_nat_read R R' A T bv xb f : rnfo bv = Some xb ->
  (forall C, In C (stuck_clauses A) -> clause_ok C = true -> rnfo (T (face_mgu C)) = f C) ->
  rstuck_nat R R' A T bv = opt_rd (rcom_nat R R' A f xb).
Proof. intros Hb Hf; unfold rstuck_nat; rewrite Hb; f_equal; apply rcom_nat_ext_ok, Hf. Qed.
