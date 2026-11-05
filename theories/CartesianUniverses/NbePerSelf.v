(** Closures equal to themselves at a level in C4's completeness model,
    for lowering a derivation's level (C4's Norm, part (n3d8g7c5b3a),
    docs/plans/c4-norm.md, NbePerLower.v): [tself j A ρ δ] says the
    closure is equal to itself at the level [j]; it holds of either
    side of a derivation at [j] and under stages, and the parts of a
    closure equal to itself are, at each type former ([tself_pi] to
    [tself_ne]). Two derivations from one closure, or one from the
    other's right closure, have equal relations at any levels
    ([rel_l], [rel_r]).

    Source: Written here, for C4's relations; the inversions follow
    NbePerIrrel.v's [teq_irrel], whose constructors needing a closure
    off its head are dismissed alike. C3's model has no levels.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbePerLevels, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbePerExt, CartesianUniverses.Equivalences,
    CartesianInterval.Decision,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision Stages.
From Loquat.CartesianUniverses Require Import NbePerIrrel NbePerLevels NbePerExt Equivalences.
From Loquat.CartesianUniverses Require Export NbeSubst.
Import ListNotations.

(** * Closures equal to themselves *)

(** [tself j A ρ δ]: the closure is equal to itself at the level [j]. *)
Definition tself (j : nat) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  exists R0, teq j A rho delta A rho delta R0.

Lemma tself_l j A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq j A rho delta A' rho' delta' R -> tself j A rho delta.
Proof. intros G G' D; exists R; exact (teq_refl_lvl _ _ _ _ _ _ _ _ G G' D). Qed.

Lemma tself_r j A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq j A rho delta A' rho' delta' R -> tself j A' rho' delta'.
Proof.
  intros G G' D; apply (tself_l _ _ _ _ A rho delta R G' G).
  exact (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G'))).
Qed.

Lemma tself_shift j A rho delta tau : cereg rho -> tself j A rho delta ->
  tself j A (cenv_shift tau rho) (dcomp tau delta).
Proof.
  intros G (R0 & D); destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D G G tau) as (R1 & D1 & _); exists R1; exact D1.
Qed.

(** Two derivations from one closure, at any levels, have equal
    relations; so do a derivation and one from its right closure. *)
Lemma rel_l l j A rho delta A' rho' delta' R A'' rho'' delta'' R' : cereg rho -> cereg rho'' ->
  teq l A rho delta A' rho' delta' R -> teq j A rho delta A'' rho'' delta'' R' -> releq R R'.
Proof. intros G G'' D D'; exact (teq_irrel_lvl _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_mono _ G) (cereg_mono _ G'') D D'). Qed.

Lemma rel_r l j A rho delta A' rho' delta' R A'' rho'' delta'' R' : cereg rho -> cereg rho' -> cereg rho'' ->
  teq l A rho delta A' rho' delta' R -> teq j A' rho' delta' A'' rho'' delta'' R' -> releq R R'.
Proof.
  intros G G' G'' D D'.
  apply (rel_l _ _ _ _ _ _ _ _ _ _ _ _ _ G' G'' (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G'))) D').
Qed.

Lemma per_diag R c c' : per R -> R c c' -> R c c /\ R c' c'.
Proof. intros (Sy & Tr) H; split; [exact (Tr _ _ _ H (Sy _ _ H)) | exact (Tr _ _ _ (Sy _ _ H) H)]. Qed.

Lemma rel_creg j A rho delta A' rho' delta' R c c' :
  teq j A rho delta A' rho' delta' R -> R c c' -> creg c /\ creg c'.
Proof. intros D; exact (teq_creg j (uels j) (fun i _ => uels_creg j i) _ _ _ _ _ _ _ D c c'). Qed.

(** A closure equal to itself at [j], by its derivation from itself,
    as [tself_l] reads it. *)
Lemma tself_of j A rho delta A' rho' delta' R :
  teq j A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> tself j A rho delta.
Proof. intros D G G'; exact (tself_l _ _ _ _ _ _ _ _ G G' D). Qed.

(** The constructors that need a closure off its head, dismissed. *)
Ltac dismiss G :=
  try (unfold lhead in *; congruence);
  try (match goal with
       | Hx : ccodes (ceval ?t ?r ?d), He : ccne (ceval ?t ?r ?d) dvar ?e |- _ =>
           let A1 := fresh in let d1 := fresh in let Hc := fresh in
           destruct (proj1 Hx) as (A1 & d1 & Hc);
           destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G)) He Hc)
       | Hx : ccodes (ceval ?t ?r ?d), Hl : lhead (TEl ?t) ?r ?d |- _ =>
           let A1 := fresh in let d1 := fresh in let Hc := fresh in
           destruct (proj1 Hx) as (A1 & d1 & Hc); destruct (Hl _ _ Hc)
       end).

(** A closure equal to itself, by a derivation from it among the
    hypotheses. *)
Ltac tof := eapply tself_of;
  [match goal with H : _ |- _ => solve [eapply H; eauto 1] end | reg | reg].

(** * The parts of a closure equal to itself *)

Lemma tself_pi j A B rho delta : cereg rho -> tself j (TPi A B) rho delta ->
  exists RA0 : (nat -> nat) -> stage -> crel,
  (forall xi sigma, teq j A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
     A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA0 xi sigma)) /\
  (forall xi sigma a a', RA0 xi sigma a a' ->
     tself j B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)).
Proof.
  intros G (R0 & K); inversion K; subst; dismiss G.
  exists RA; split; [assumption |]; intros xi sigma a a' Ha.
  match goal with HA : forall xi sigma, teq_ _ _ A _ _ _ _ _ (RA xi sigma) |- _ =>
    destruct (rel_creg _ _ _ _ _ _ _ _ _ _ (HA xi sigma) Ha) as (Ca & Ca') end.
  tof.
Qed.

Lemma tself_sigma j A B rho delta : cereg rho -> tself j (TSigma A B) rho delta ->
  (exists RA0, teq j A rho delta A rho delta RA0 /\
     forall a a', RA0 a a' -> tself j B (ccons a rho) delta) /\
  (exists RA : (nat -> nat) -> stage -> crel,
    (forall xi sigma, teq j A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) /\
    (forall xi sigma a a', RA xi sigma a a' ->
       tself j B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta))).
Proof.
  intros G (R0 & K); inversion K; subst; dismiss G.
  split; [exists RA0 | exists RA]; (split; [assumption |]).
  - intros a a' Ha.
    match goal with HA : teq_ _ _ A _ _ _ _ _ RA0 |- _ =>
      destruct (rel_creg _ _ _ _ _ _ _ _ _ _ HA Ha) as (Ca & Ca') end.
    tof.
  - intros xi sigma a a' Ha.
    match goal with HA : forall xi sigma, teq_ _ _ A _ _ _ _ _ (RA xi sigma) |- _ =>
      destruct (rel_creg _ _ _ _ _ _ _ _ _ _ (HA xi sigma) Ha) as (Ca & Ca') end.
    tof.
Qed.

Lemma tself_path j A a0 a1 rho delta : cereg rho -> tself j (TPath A a0 a1) rho delta ->
  (forall sigma r, tself j A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))) /\
  tself j A rho (dscons d0 delta) /\ tself j A rho (dscons d1 delta).
Proof.
  intros G (R0 & K); inversion K; subst; dismiss G.
  split; [intros sigma r |]; [| split]; tof.
Qed.

Lemma tself_glue j a T f B rho delta : cereg rho -> decide [] (csubst delta a) = false ->
  tself j (TGlue a T f B) rho delta ->
  tself j B rho delta /\ (forall sigma, tself j B (cenv_shift sigma rho) (dcomp sigma delta)) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     tself j T (cenv_shift sigma rho) (dcomp sigma delta)) /\
  (forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
     tself j T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     tself j (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)).
Proof.
  intros G Ha (R0 & K); inversion K; subst; dismiss G.
  split; [| split; [intros sigma | split; [intros sigma Hs | split; [intros sigma s Hs | intros sigma Hs]]]];
    tof.
Qed.

Lemma tself_glue_on j a T f B rho delta : cereg rho -> decide [] (csubst delta a) = true ->
  tself j (TGlue a T f B) rho delta -> tself j T rho delta.
Proof. intros G Ha (R0 & K); inversion K; subst; dismiss G; tof. Qed.

Lemma tself_el j t rho delta : cereg rho -> ccodes (ceval t rho delta) -> tself j (TEl t) rho delta ->
  forall A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
  tself j A1 (ccode_env (ceval t rho delta) dvar) delta1.
Proof. intros G Hc (R0 & K); inversion K; subst; dismiss G; intros A1 d1 K1; tof. Qed.

Lemma tself_ne j t rho delta e : cereg rho -> ccne (ceval t rho delta) dvar e -> tself j (TEl t) rho delta ->
  forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
  tself j A1 (ccode_env (ceval t rho delta) sigma) delta1.
Proof. intros G He (R0 & K); inversion K; subst; dismiss G; intros sigma A1 d1 K1; tof. Qed.
