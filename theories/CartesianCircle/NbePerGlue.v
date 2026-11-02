(** The clauses of C3's relations at Glue closures off their
    cofibrations, restated for the laws of NbePerLawsGlue.v: [cper] as
    the relation of the [unglue]s and of [T] where the cofibration
    holds later, and [cteq] as [gteq], with its interchanges as
    [ich] (NbeClaws.v), with the agreement of the readbacks of their
    equivalences ([ceqv]), symmetric and transitive; and a closure
    equal to such a Glue closure has a Glue head off its cofibration.

    Source: Written here, following C2's NbePerGlue.v (CartesianGlue),
    unchanged, and NbePer.v, whose clauses it restates, and through it Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 7 (p. 9).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeClaws, CartesianInterval.Stages,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision.
From Loquat.CartesianCircle Require Export NbeClaws.
Import ListNotations.

(** * The clauses of Glue closures off their cofibrations *)

(** [c] and [c'] relate at [T] at every later stage where [a] holds. *)
Definition ctper (a : cof) (T : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  forall s, decide [] (csubst (dcomp s delta) a) = true ->
    cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c').

(** The [unglue] of a Glue closure. *)
Definition cung (a : cof) (f : tm) (rho : cenv) (delta : stage) (c : comp) : comp :=
  cunglue a rho delta (ceval f rho delta) c.

Lemma cper_glue_off a T f B rho delta c c' : decide [] (csubst delta a) = false ->
  cper (TGlue a T f B) rho delta c c' <->
  creg c /\ creg c' /\ cper B rho delta (cung a f rho delta c) (cung a f rho delta c') /\
  ctper a T rho delta c c'.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** The equality of two Glue closures off their cofibrations, with its
    interchanges as [ich]. *)
Definition gteq (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage)
  (a' : cof) (T' : ty) (f' : tm) (B' : ty) (rho' : cenv) (delta' : stage) : Prop :=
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
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) /\
  ich (cper B rho delta) (ctper a T rho delta) (cung a f rho delta) (cung a' f' rho' delta') /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = false ->
     ich (cper B (cenv_shift sigma rho) (dcomp sigma delta))
       (ctper a T (cenv_shift sigma rho) (dcomp sigma delta))
       (cung a f (cenv_shift sigma rho) (dcomp sigma delta))
       (cung a' f' (cenv_shift sigma rho') (dcomp sigma delta'))) /\
  ceqv a T f B rho delta T' f' B' rho' delta'.

Lemma cteq_glue_off a T f B rho delta a' T' f' B' rho' delta' :
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' <->
  gteq a T f B rho delta a' T' f' B' rho' delta'.
Proof.
  intros E E'. simpl. rewrite E, E'. unfold gteq, ich, ctper, cung. split.
  - intros (D & B0 & Bs & Ts & Tss & F & I1 & I2 & I1s & I2s & Q).
    do 6 (split; [assumption |]). split; [split; assumption |].
    split; [| exact Q].
    intros sigma Hs; split; intros c c'; [apply I1s | apply I2s]; exact Hs.
  - intros (D & B0 & Bs & Ts & Tss & F & (I1 & I2) & Is & Q).
    do 6 (split; [assumption |]). split; [exact I1 | split; [exact I2 |]].
    split; [| split; [| exact Q]];
      intros sigma c c' Hs; [apply (proj1 (Is sigma Hs)) | apply (proj2 (Is sigma Hs))].
Qed.

(** [ceqv] is symmetric and transitive between closures whose
    cofibrations hold at the same later stages, since a computation
    reads back to at most one normal form from some fuel on. *)
Lemma ceqv_sym a T f B rho delta a' T' f' B' rho' delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ceqv a T f B rho delta T' f' B' rho' delta' -> ceqv a' T' f' B' rho' delta' T f B rho delta.
Proof.
  intros D Q xi sigma Hs. rewrite <- D in Hs.
  destruct (Q xi sigma Hs) as (t & H & H'). exists t; split; assumption.
Qed.

Lemma ceqv_trans_l a T f B rho delta a' T' f' B' rho' delta' T'' f'' B'' rho'' delta'' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ceqv a T f B rho delta T' f' B' rho' delta' -> ceqv a T f B rho delta T'' f'' B'' rho'' delta'' ->
  ceqv a' T' f' B' rho' delta' T'' f'' B'' rho'' delta''.
Proof.
  intros D Q Q'' xi sigma Hs. rewrite <- D in Hs.
  destruct (Q xi sigma Hs) as (t & H & H'), (Q'' xi sigma Hs) as (t'' & H1 & H'').
  rewrite (crbe_unique _ _ _ _ _ _ H1 H) in H''. exists t; split; assumption.
Qed.

Lemma ceqv_trans_r a T f B rho delta a' T' f' B' rho' delta' T'' f'' B'' rho'' delta'' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ceqv a T f B rho delta T' f' B' rho' delta' -> ceqv a' T' f' B' rho' delta' T'' f'' B'' rho'' delta'' ->
  ceqv a T f B rho delta T'' f'' B'' rho'' delta''.
Proof.
  intros D Q Q' xi sigma Hs. pose proof Hs as Hs'; rewrite D in Hs'.
  destruct (Q xi sigma Hs) as (t & H & H'), (Q' xi sigma Hs') as (t' & H1 & H'').
  rewrite (crbe_unique _ _ _ _ _ _ H1 H') in H''. exists t; split; assumption.
Qed.

(** A closure equal to a Glue closure off its cofibration has a Glue
    head off its cofibration. *)
Lemma cteq_glue_inv a T f B rho delta A' rho' delta' :
  decide [] (csubst delta a) = false -> cteq (TGlue a T f B) rho delta A' rho' delta' ->
  exists a' T' f' B', ty_head A' delta' = TGlue a' T' f' B' /\
    decide [] (csubst delta' a') = false.
Proof.
  intros E H. simpl in H. rewrite E in H.
  destruct (ty_head A' delta') as [| | | | a' T' f' B' |] eqn:Eh; try contradiction H.
  exists a', T', f', B'; split; [reflexivity | exact (ty_head_off _ _ _ _ _ _ Eh)].
Qed.

(** * Two lemmas the laws use *)

Lemma claws_per A rho delta A' rho' delta' :
  claws A rho delta A' rho' delta' -> per (cper A rho delta).
Proof. intros (_ & S & T); split; assumption. Qed.
