(** The clauses of C2-Plain's relations at a Glue closure off its
    cofibration, named: [ctper], the relation of [T] at the later stages
    where the cofibration holds; [cung], the [unglue] of a closure; and
    [gteq], the equality of two Glue closures, with its interchanges of
    [unglue]s written as [ich] (NbeClaws.v).

    Source: Written here, following C2's NbePerGlue.v (CartesianGlue),
    with the clauses that relate both open terms of the equivalences
    (NbePer.v).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeClaws, CartesianInterval.Stages,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision.
From Loquat.CartesianGlue_Plain Require Export NbeClaws.
Import ListNotations.

(** * The clauses of Glue closures off their cofibrations *)

(** [c] and [c'] relate at [T] at every later stage where [a] holds. *)
Definition ctper (a : cof) (T : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  forall s, decide [] (csubst (dcomp s delta) a) = true ->
    cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c').

(** The [unglue] of a Glue closure. *)
Definition cung (a : cof) (e : tm) (rho : cenv) (delta : stage) (c : comp) : comp :=
  cunglue a e rho delta c.

Lemma cper_glue_off a T e B rho delta c c' : decide [] (csubst delta a) = false ->
  cper (TGlue a T e B) rho delta c c' <->
  creg c /\ creg c' /\ cper B rho delta (cung a e rho delta c) (cung a e rho delta c') /\
  ctper a T rho delta c c'.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** The environment after the renaming [ξ] and the stage [σ]. *)
Definition cenv_at (xi : nat -> nat) (sigma : stage) (rho : cenv) : cenv :=
  cenv_ren xi (cenv_shift sigma rho).

(** The equality of two Glue closures off their cofibrations, with its
    interchanges as [ich]. *)
Definition gteq (a : cof) (T : ty) (e : tm) (B : ty) (rho : cenv) (delta : stage)
  (a' : cof) (T' : ty) (e' : tm) (B' : ty) (rho' : cenv) (delta' : stage) : Prop :=
  (qform e /\ qform e') /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) /\
  cteq B rho delta B' rho' delta' /\
  (forall sigma,
     cteq B (cenv_shift sigma rho) (dcomp sigma delta)
       B' (cenv_shift sigma rho') (dcomp sigma delta')) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq T (cenv_shift sigma rho) (dcomp sigma delta)
       T' (cenv_shift sigma rho') (dcomp sigma delta')) /\
  (forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
     cteq T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
       T' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta'))) /\
  (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq B (cenv_at xi sigma rho) (dcomp sigma delta) B' (cenv_at xi sigma rho') (dcomp sigma delta') /\
     cteq T (cenv_at xi sigma rho) (dcomp sigma delta) T' (cenv_at xi sigma rho') (dcomp sigma delta')) /\
  (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_at xi sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_at xi sigma rho) (dcomp sigma delta)
       (capply (qfun e) (cenv_at xi sigma rho) (dcomp sigma delta) x)
       (capply (qfun e') (cenv_at xi sigma rho') (dcomp sigma delta') x')) /\
  (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall y y',
     cper B (cenv_at xi sigma rho) (dcomp sigma delta) y y' ->
     cper T (cenv_at xi sigma rho) (dcomp sigma delta)
       (capply (qinv e) (cenv_at xi sigma rho) (dcomp sigma delta) y)
       (capply (qinv e') (cenv_at xi sigma rho') (dcomp sigma delta') y')) /\
  ich (cper B rho delta) (ctper a T rho delta) (cung a e rho delta) (cung a' e' rho' delta') /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = false ->
     ich (cper B (cenv_shift sigma rho) (dcomp sigma delta))
       (ctper a T (cenv_shift sigma rho) (dcomp sigma delta))
       (cung a e (cenv_shift sigma rho) (dcomp sigma delta))
       (cung a' e' (cenv_shift sigma rho') (dcomp sigma delta'))).

Lemma cteq_glue_off a T e B rho delta a' T' e' B' rho' delta' :
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq (TGlue a T e B) rho delta (TGlue a' T' e' B') rho' delta' <->
  gteq a T e B rho delta a' T' e' B' rho' delta'.
Proof.
  intros E E'. simpl. rewrite E, E'. unfold gteq, ich, ctper, cung, cenv_at. split.
  - intros (Q & D & B0 & Bs & Ts & Tss & BTx & F & G & I1 & I2 & I1s & I2s).
    do 9 (split; [assumption |]). split; [split; assumption |].
    intros sigma Hs; split; intros c c'; [apply I1s | apply I2s]; exact Hs.
  - intros (Q & D & B0 & Bs & Ts & Tss & BTx & F & G & (I1 & I2) & Is).
    do 9 (split; [assumption |]). split; [exact I1 | split; [exact I2 |]].
    split; intros sigma c c' Hs; [apply (proj1 (Is sigma Hs)) | apply (proj2 (Is sigma Hs))].
Qed.

(** A closure equal to a Glue closure off its cofibration has a Glue
    head off its cofibration. *)
Lemma cteq_glue_inv a T e B rho delta A' rho' delta' :
  decide [] (csubst delta a) = false -> cteq (TGlue a T e B) rho delta A' rho' delta' ->
  exists a' T' e' B', ty_head A' delta' = TGlue a' T' e' B' /\
    decide [] (csubst delta' a') = false.
Proof.
  intros E H. simpl in H. rewrite E in H.
  destruct (ty_head A' delta') as [| | | | a' T' e' B'] eqn:Eh; try contradiction H.
  exists a', T', e', B'; split; [reflexivity | exact (ty_head_off _ _ _ _ _ _ Eh)].
Qed.

(** * Two lemmas the laws use *)

Lemma claws_per A rho delta A' rho' delta' :
  claws A rho delta A' rho' delta' -> per (cper A rho delta).
Proof. intros (_ & S & T); split; assumption. Qed.

Lemma dec_shift a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a)
                  = decide [] (csubst (dcomp s (dcomp sigma delta')) a').
Proof.
  intros D sigma s.
  rewrite <- (csubst_seq _ _ a (dcomp_assoc s sigma delta)),
    <- (csubst_seq _ _ a' (dcomp_assoc s sigma delta')).
  apply D.
Qed.
