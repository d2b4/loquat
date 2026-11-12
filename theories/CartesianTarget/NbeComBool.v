(** Kan composition at [bool] in C5's completeness model, on
    computations: two compositions along one direction and under one
    cofibration, with related bases, with tubes related where the
    cofibration holds, and with each tube agreeing there with its base
    at the source, are related at [bool]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeComBool.v
    (CartesianUniverses), whose header gives the sources.
    Departures: the tubes are read at the consistent clauses of the
    stuck cofibration, at each clause's unifier, as in NbeComRead.v,
    where C4's were read on its faces.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export NbeComRead.
From Loquat.CartesianTarget Require Import NbeCperStat NbeStageCases.
Import ListNotations.

(** * Two compositions *)

(** Compositions at [bool] along one direction and under one
    cofibration, whose bases are related, whose tubes are related where
    the cofibration holds, and whose tubes agree there with their bases
    at the source, are related at [bool]. *)
Theorem cper_com_bool r r' a t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cper TBool rho delta (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b' rho' delta))) ->
  cper TBool rho delta (ceval (com TBool r r' a t b) rho delta)
    (ceval (com TBool r r' a t' b') rho' delta).
Proof.
  intros G G' Hb Ht Htb Htb'; apply (cper_bool_iff rho delta _ _ G).
  apply (cper_bool_iff rho delta _ _ G) in Hb.
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; apply (cper_bool_iff rho delta _ _ G), Ht, Ha).
  assert (Htb0 : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b rho delta)))
    by (intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb, Ha).
  assert (Htb0' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b' rho' delta)))
    by (intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb', Ha).
  clear Ht Htb Htb'; rename Ht0 into Ht, Htb0 into Htb, Htb0' into Htb'.
  destruct bool_rel_per as (Sy & Tr).
  pose proof (Tr _ _ _ Hb (Sy _ _ Hb)) as Hbl.
  pose proof (Tr _ _ _ (Sy _ _ Hb) Hb) as Hbr.
  assert (Htl : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Ht sigma x Ha) (Sy _ _ (Ht sigma x Ha)))).
  assert (Htr : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t' rho' delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Sy _ _ (Ht sigma x Ha)) (Ht sigma x Ha))).
  split; [apply creg_eval, G |]; split; [apply creg_eval, G' |].
  split; [split; [exact (com_rnfs _ _ _ _ _ _ _ G Hbl Htl)
                 | exact (com_stable _ _ _ _ _ _ _ G Hbl Htl Htb)] |].
  split; [split; [exact (com_rnfs _ _ _ _ _ _ _ G' Hbr Htr)
                 | exact (com_stable _ _ _ _ _ _ _ G' Hbr Htr Htb')] |].
  intros sigma.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & H').
    exists x; split; [apply (com_read_refl _ _ _ _ _ _ _ G _ _ Er), H
                     | apply (com_read_refl _ _ _ _ _ _ _ G' _ _ Er), H'].
  - destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma (dsubst (dcomp sigma delta) r') Ea)))) dvar)
      as (x & H & H').
    exists x; split; [apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), H
                     | apply (com_read_tube _ _ _ _ _ _ _ G' _ _ Er Ea), H'].
  - destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (xb & (mb1 & Hb1) & (mb2 & Hb2)).
    destruct (ev_forall (stuck_clauses (csubst (dcomp sigma delta) a)) (fun C n =>
      clause_ok C = true -> exists y,
      cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\
      rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
              (face_mgu C)) = Some y /\
      rnfo (eval n t' (venv dshift (venv sigma (cat rho' (S n)))) (dup (dcomp sigma delta))
              (face_mgu C)) = Some y)) as (m0 & H0).
    { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
      destruct (proj2 (proj2 (proj2 (proj2
        (Ht (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok))))) dvar)
        as (y & (m1 & H1) & (m2 & H2)).
      exists (Nat.max m1 m2); intros n Hn _; exists y; split; [exists m1; exact H1 |]; split.
      - apply (rnfo_le _ _ (proj1 (com_face_le _ _ _ G n sigma C)) y), H1; lia.
      - apply (rnfo_le _ _ (proj1 (com_face_le _ _ _ G' n sigma C)) y), H2; lia. }
    pose (M := Nat.max m0 (Nat.max mb1 mb2)).
    assert (HM : m0 <= M /\ mb1 <= M /\ mb2 <= M) by (unfold M; lia); clearbody M.
    assert (Ebl : forall n, M <= n -> rnfo (eval n b (cat rho (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G n sigma) xb), Hb1; lia).
    assert (Ebr : forall n, M <= n -> rnfo (eval n b' (cat rho' (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G' n sigma) xb), Hb2; lia).
    (* From [M] on, both sides read one stuck composition. *)
    assert (Ec : forall n, M <= n ->
      ceval (com TBool r r' a t b) rho delta (S n) sigma
        = ceval (com TBool r r' a t b) rho delta (S M) sigma /\
      ceval (com TBool r r' a t' b') rho' delta (S n) sigma
        = ceval (com TBool r r' a t b) rho delta (S M) sigma).
    { intros n Hn; rewrite !com_at_stuck by assumption; split; apply rstuck_ext.
      - rewrite (Ebl n Hn), (Ebl M (le_n _)); reflexivity.
      - intros C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & E1 & _).
        destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity.
      - rewrite (Ebr n Hn), (Ebl M (le_n _)); reflexivity.
      - intros C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & _ & E1).
        destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity. }
    assert (EX : exists X, ceval (com TBool r r' a t b) rho delta (S M) sigma = RNf X).
    { rewrite com_at_stuck by assumption; apply (rstuck_some _ _ _ _ _ xb (Ebl M (le_n _))).
      intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & _ & E & _); rewrite E; discriminate. }
    destruct EX as (X & EX); exists X; split; exists (S M); intros [| m'] Hm'; try lia.
    + rewrite (proj1 (Ec m' ltac:(lia))), EX; reflexivity.
    + rewrite (proj2 (Ec m' ltac:(lia))), EX; reflexivity.
Qed.
