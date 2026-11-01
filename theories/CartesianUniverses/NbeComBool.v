(** Kan composition at [bool] in C4's completeness model, on
    computations (C4's Norm, part (n3d8g1), docs/plans/c4-norm.md): two
    compositions along one direction and under one cofibration, with
    related bases, with tubes related where the cofibration holds, and
    with each tube agreeing there with its base at the source, are
    related at [bool].

    Source: Written here, following C3's NbeComBool.v
    (CartesianCircle), unchanged but for its imports and for C4's
    relation at [bool]: the premises are read at [bool_rel]
    (NbeCperStat.v's [cper_bool_iff]), and reflexivity and symmetry
    are [bool_rel_per]'s (NbePerSym.v) where C3's are [cper]'s. C3's
    file follows C2's and C1c's NbeComBool.v, and through them C1b's
    NbeComNatural.v (CartesianPaths), whose composition in the model it
    restates for the relation at [bool] of computations: both sides
    read one normal form at each stage, since a stuck composition
    depends only on the normal forms of its base and of its tube on the
    faces (NbeComStage.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComRead,
    CartesianUniverses.NbeCtx, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbePerSym, CartesianInterval.Faces,
    CartesianInterval.Semantics, CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Semantics StageCases.
From Loquat.CartesianUniverses Require Export NbeComRead.
From Loquat.CartesianUniverses Require Import NbeCtx NbeCperStat NbePerSym.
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
    destruct (ev_forall (faces (csubst (dcomp sigma delta) a)) (fun e n => exists y,
      cnf (ctube t rho delta (face_stage e sigma) (dvar 0)) dvar y /\
      rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
              (dup (face_mgu e))) = Some y /\
      rnfo (eval n t' (venv dshift (venv sigma (cat rho' (S n)))) (dup (dcomp sigma delta))
              (dup (face_mgu e))) = Some y)) as (m0 & H0).
    { intros e He.
      destruct (proj2 (proj2 (proj2 (proj2
        (Ht (face_stage e sigma) (dvar 0) (face_stage_sat _ _ _ _ He))))) dvar)
        as (y & (m1 & H1) & (m2 & H2)).
      exists (Nat.max m1 m2); intros n Hn; exists y; split; [exists m1; exact H1 |]; split.
      - apply (rnfo_le _ _ _ (proj1 (com_face_le _ _ _ G n sigma e))), H1; lia.
      - apply (rnfo_le _ _ _ (proj1 (com_face_le _ _ _ G' n sigma e))), H2; lia. }
    pose (M := Nat.max m0 (Nat.max mb1 mb2)).
    assert (HM : m0 <= M /\ mb1 <= M /\ mb2 <= M) by (unfold M; lia); clearbody M.
    assert (Ebl : forall n, M <= n -> rnfo (eval n b (cat rho (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ _ (base_le _ _ _ G n sigma)), Hb1; lia).
    assert (Ebr : forall n, M <= n -> rnfo (eval n b' (cat rho' (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ _ (base_le _ _ _ G' n sigma)), Hb2; lia).
    (* From [M] on, both sides read one stuck composition. *)
    assert (Ec : forall n, M <= n ->
      ceval (com TBool r r' a t b) rho delta (S n) sigma
        = ceval (com TBool r r' a t b) rho delta (S M) sigma /\
      ceval (com TBool r r' a t' b') rho' delta (S n) sigma
        = ceval (com TBool r r' a t b) rho delta (S M) sigma).
    { intros n Hn; rewrite !com_at_stuck by assumption; split; apply rstuck_ext.
      - rewrite (Ebl n Hn), (Ebl M (le_n _)); reflexivity.
      - intros e He; destruct (H0 n ltac:(lia) e He) as (y1 & C1 & E1 & _).
        destruct (H0 M ltac:(lia) e He) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity.
      - rewrite (Ebr n Hn), (Ebl M (le_n _)); reflexivity.
      - intros e He; destruct (H0 n ltac:(lia) e He) as (y1 & C1 & _ & E1).
        destruct (H0 M ltac:(lia) e He) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity. }
    assert (EX : exists X, ceval (com TBool r r' a t b) rho delta (S M) sigma = RNf X).
    { rewrite com_at_stuck by assumption; apply (rstuck_some _ _ _ _ _ xb (Ebl M (le_n _))).
      intros e He; destruct (H0 M ltac:(lia) e He) as (y & _ & E & _); rewrite E; discriminate. }
    destruct EX as (X & EX); exists X; split; exists (S M); intros [| m'] Hm'; try lia.
    + rewrite (proj1 (Ec m' ltac:(lia))), EX; reflexivity.
    + rewrite (proj2 (Ec m' ltac:(lia))), EX; reflexivity.
Qed.
