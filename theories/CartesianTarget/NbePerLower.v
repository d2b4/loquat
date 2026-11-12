(** Lowering the level of a derivation of C5's completeness model: a
    derivation of [teq] at the level [l] is one at the level [j], with
    the same relation, when either of its closures is equal to itself at
    [j] ([teq_lower]). The Kan clause of a code at [TU j] ([ukel],
    NbeKanClause.v) gives the Kan predicate against right sides equal at
    [j], while a valid line asks it against right sides equal at the
    line's level (C4's NbeKanLine.v's [ckan_line]); lowering moves the
    right side's equality between the two (the decision of 2026-11-05 on
    the levels of the decodings' case). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerLower.v
    (CartesianUniverses), whose header gives the source and departures.
    Departure: C5's derivations have cases at [nat], the empty type,
    unit, sums and identity types, the last two through [tself_sum] and
    [tself_id], stated here; Syntax.v's [csubst_ext] of C1a-Conj for
    C1a's [csubst_seq].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeRegularRead.
From Loquat.CartesianTarget Require Export NbePerSelf.
Import ListNotations.

(** * The parts of a sum or identity type equal to itself *)

Lemma tself_sum j A B rho delta : cereg rho -> tself j (TSum A B) rho delta ->
  (forall xi sigma, tself j A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
  (forall xi sigma, tself j B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
Proof. intros G (R0 & K); inversion K; subst; dismiss G; split; intros xi sigma; tof. Qed.

Lemma tself_id j A a0 a1 rho delta : cereg rho -> tself j (TId A a0 a1) rho delta ->
  (forall xi sigma, tself j A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
  (forall xi sigma, tself j (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
     (dcomp sigma delta)).
Proof. intros G (R0 & K); inversion K; subst; dismiss G; split; intros xi sigma; tof. Qed.

(** * Lowering *)

(** A derivation at the level [l] is one at the level [j], with the
    same relation, when either closure is equal to itself at [j]. *)
Theorem teq_lower l j A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  tself j A rho delta \/ tself j A' rho' delta' -> teq j A rho delta A' rho' delta' R.
Proof.
  unfold teq at 1; induction 1; intros G G' K.
  - apply teq_bool; assumption.
  - apply teq_s1; assumption.
  - apply teq_nat; assumption.
  - apply teq_empty; assumption.
  - apply teq_unit; assumption.
  - (* universes *)
    assert (Hj0 : j0 < j) by (destruct K as [(R0 & K) | (R0 & K)]; inversion K; subst; dismiss G'; dismiss G; assumption).
    apply teq_univ; [exact Hj0 |].
    exact (releq_trans _ _ _ H0 (releq_trans _ _ _ (uels_lt _ _ H) (releq_sym _ _ (uels_lt _ _ Hj0)))).
  - (* Π *)
    assert (Gs : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho))) by (intros; reg).
    assert (Gs' : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho'))) by (intros; reg).
    assert (P : forall xi sigma, per (RA xi sigma)) by (intros xi sigma;
      exact (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ (H xi sigma) (cereg_mono _ (Gs xi sigma)) (cereg_mono _ (Gs' xi sigma))))).
    apply teq_pi with (RA := RA) (RB := RB); [| | exact H3].
    + intros xi sigma; apply H0; [apply Gs | apply Gs' |].
      destruct K as [K | K]; [left; destruct (tself_pi _ _ _ _ _ G K) as (RA0 & HA & _)
                             | right; destruct (tself_pi _ _ _ _ _ G' K) as (RA0 & HA & _)];
        exists (RA0 xi sigma); apply HA.
    + intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H xi sigma) Ha) as (Ca & Ca').
      apply H2; [exact Ha | reg | reg |]; destruct K as [K | K]; [left | right].
      * destruct (tself_pi _ _ _ _ _ G K) as (RA0 & HA & HB); apply (HB xi sigma a a).
        apply (rel_l _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs xi sigma) (H xi sigma) (HA xi sigma)).
        exact (proj1 (per_diag _ _ _ (P xi sigma) Ha)).
      * destruct (tself_pi _ _ _ _ _ G' K) as (RA0 & HA & HB); apply (HB xi sigma a' a').
        apply (rel_r _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Gs' xi sigma) (H xi sigma) (HA xi sigma)).
        exact (proj2 (per_diag _ _ _ (P xi sigma) Ha)).
  - (* Σ *)
    assert (Gs : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho))) by (intros; reg).
    assert (Gs' : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho'))) by (intros; reg).
    assert (P0 : per RA0) by exact (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ H (cereg_mono _ G) (cereg_mono _ G'))).
    assert (P : forall xi sigma, per (RA xi sigma)) by (intros xi sigma;
      exact (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ (H2 xi sigma) (cereg_mono _ (Gs xi sigma)) (cereg_mono _ (Gs' xi sigma))))).
    apply teq_sigma with (RA0 := RA0) (RB0 := RB0) (RA := RA) (RB := RB); [| | | | exact H6 | exact H7].
    + apply IHteq_; [exact G | exact G' |].
      destruct K as [K | K]; [left; destruct (tself_sigma _ _ _ _ _ G K) as ((RA1 & HA & _) & _)
                             | right; destruct (tself_sigma _ _ _ _ _ G' K) as ((RA1 & HA & _) & _)];
        exists RA1; exact HA.
    + intros a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ H Ha) as (Ca & Ca').
      apply H1; [exact Ha | reg | reg |]; destruct K as [K | K]; [left | right].
      * destruct (tself_sigma _ _ _ _ _ G K) as ((RA1 & HA & HB) & _); apply (HB a a).
        apply (rel_l _ _ _ _ _ _ _ _ _ _ _ _ _ G G H HA); exact (proj1 (per_diag _ _ _ P0 Ha)).
      * destruct (tself_sigma _ _ _ _ _ G' K) as ((RA1 & HA & HB) & _); apply (HB a' a').
        apply (rel_r _ _ _ _ _ _ _ _ _ _ _ _ _ G G' G' H HA); exact (proj2 (per_diag _ _ _ P0 Ha)).
    + intros xi sigma; apply H3; [apply Gs | apply Gs' |].
      destruct K as [K | K]; [left; destruct (tself_sigma _ _ _ _ _ G K) as (_ & (RA1 & HA & _))
                             | right; destruct (tself_sigma _ _ _ _ _ G' K) as (_ & (RA1 & HA & _))];
        exists (RA1 xi sigma); apply HA.
    + intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H2 xi sigma) Ha) as (Ca & Ca').
      apply H5; [exact Ha | reg | reg |]; destruct K as [K | K]; [left | right].
      * destruct (tself_sigma _ _ _ _ _ G K) as (_ & (RA1 & HA & HB)); apply (HB xi sigma a a).
        apply (rel_l _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs xi sigma) (H2 xi sigma) (HA xi sigma)).
        exact (proj1 (per_diag _ _ _ (P xi sigma) Ha)).
      * destruct (tself_sigma _ _ _ _ _ G' K) as (_ & (RA1 & HA & HB)); apply (HB xi sigma a' a').
        apply (rel_r _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Gs' xi sigma) (H2 xi sigma) (HA xi sigma)).
        exact (proj2 (per_diag _ _ _ (P xi sigma) Ha)).
  - (* paths *)
    apply teq_path with (RA := RA) (RA0 := RA0) (RA1 := RA1); [| | | exact H3 | exact H4 | exact H5].
    + intros sigma r; apply H0; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj1 (tself_path _ _ _ _ _ _ G K)) | right; apply (proj1 (tself_path _ _ _ _ _ _ G' K))].
    + apply IHteq_1; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj1 (proj2 (tself_path _ _ _ _ _ _ G K)))
                             | right; apply (proj1 (proj2 (tself_path _ _ _ _ _ _ G' K)))].
    + apply IHteq_2; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj2 (proj2 (tself_path _ _ _ _ _ _ G K)))
                             | right; apply (proj2 (proj2 (tself_path _ _ _ _ _ _ G' K)))].
  - (* sums *)
    apply teq_sum with (RA := RA) (RB := RB); [| | exact H3 | exact H4 | exact H5].
    + intros xi sigma; apply H0; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj1 (tself_sum _ _ _ _ _ G K)) | right; apply (proj1 (tself_sum _ _ _ _ _ G' K))].
    + intros xi sigma; apply H2; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj2 (tself_sum _ _ _ _ _ G K)) | right; apply (proj2 (tself_sum _ _ _ _ _ G' K))].
  - (* identity types *)
    apply teq_id with (RA := RA) (RP := RP); [| | exact H3 | exact H4 | exact H5 | exact H6].
    + intros xi sigma; apply H0; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj1 (tself_id _ _ _ _ _ _ G K)) | right; apply (proj1 (tself_id _ _ _ _ _ _ G' K))].
    + intros xi sigma; apply H2; [reg | reg |].
      destruct K as [K | K]; [left; apply (proj2 (tself_id _ _ _ _ _ _ G K)) | right; apply (proj2 (tself_id _ _ _ _ _ _ G' K))].
  - (* Glue types off their cofibrations *)
    assert (Dg : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) =
                                 decide [] (csubst (dcomp s (dcomp sigma delta')) a')).
    { intros sigma s; rewrite <- (csubst_ext _ _ a (dcomp_assoc s sigma delta)),
        <- (csubst_ext _ _ a' (dcomp_assoc s sigma delta')); apply H1. }
    apply teq_glue with (RB0 := RB0) (RB := RB) (RT := RT) (RT2 := RT2) (RE := RE); try assumption.
    + apply IHteq_; [exact G | exact G' |].
      destruct K as [K | K]; [left; apply (tself_glue _ _ _ _ _ _ _ G H K) | right; apply (tself_glue _ _ _ _ _ _ _ G' H0 K)].
    + intros sigma; apply H4; [reg | reg |].
      destruct K as [K | K]; [left; apply (tself_glue _ _ _ _ _ _ _ G H K) | right; apply (tself_glue _ _ _ _ _ _ _ G' H0 K)].
    + intros sigma Hs; apply H6; [exact Hs | reg | reg |].
      destruct K as [K | K]; [left; apply (tself_glue _ _ _ _ _ _ _ G H K), Hs
                             | right; apply (tself_glue _ _ _ _ _ _ _ G' H0 K); rewrite <- H1; exact Hs].
    + intros sigma s Hs; apply H8; [exact Hs | reg | reg |].
      destruct K as [K | K]; [left; apply (tself_glue _ _ _ _ _ _ _ G H K), Hs
                             | right; apply (tself_glue _ _ _ _ _ _ _ G' H0 K); rewrite <- Dg; exact Hs].
    + intros sigma Hs; apply H16; [exact Hs | reg | reg |].
      destruct K as [K | K]; [left; apply (tself_glue _ _ _ _ _ _ _ G H K), Hs
                             | right; apply (tself_glue _ _ _ _ _ _ _ G' H0 K); rewrite <- H1; exact Hs].
  - (* a Glue type on its cofibration on the left *)
    apply teq_glue_l; [exact H | apply IHteq_; [exact G | exact G' |]].
    destruct K as [K | K]; [left; exact (tself_glue_on _ _ _ _ _ _ _ G H K) | right; exact K].
  - (* on the right *)
    apply teq_glue_r; [exact H | exact H0 | apply IHteq_; [exact G | exact G' |]].
    destruct K as [K | K]; [left; exact K | right; exact (tself_glue_on _ _ _ _ _ _ _ G' H0 K)].
  - (* a decoding on the left *)
    assert (E1 : forall A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
              teq j A1 (ccode_env (ceval t rho delta) dvar) delta1 A' rho' delta' R).
    { intros A1 d1 K1; apply H1; [exact K1 | reg | exact G' |].
      destruct K as [K | K]; [left; exact (tself_el _ _ _ _ G H K _ _ K1) | right; exact K]. }
    assert (S1 : forall sigma A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
              tself j A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1))
      by (intros sigma A1 d1 K1; apply tself_shift; [reg | exact (tself_of _ _ _ _ _ _ _ _ (E1 _ _ K1) (cereg_code _ _ (creg_eval _ _ _ G)) G')]).
    apply teq_el_l with (Rn := Rn); [exact H | exact E1 | | | exact H6].
    + intros sigma A1 d1 A2 d2 K1 K2; apply H3; [exact K1 | exact K2 | reg | reg | right; exact (S1 _ _ _ K1)].
    + intros sigma A1 d1 e K1 Ke; apply (H5 sigma A1 d1 e); [exact K1 | exact Ke | reg | reg | right; exact (S1 _ _ _ K1)].
  - (* a decoding on the right *)
    assert (E1 : forall A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
              teq j A rho delta A1 (ccode_env (ceval t' rho' delta') dvar) delta1 R).
    { intros A1 d1 K1; apply H2; [exact K1 | exact G | reg |].
      destruct K as [K | K]; [left; exact K | right; exact (tself_el _ _ _ _ G' H0 K _ _ K1)]. }
    assert (S1 : forall sigma A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
              tself j A1 (cenv_shift sigma (ccode_env (ceval t' rho' delta') dvar)) (dcomp sigma delta1))
      by (intros sigma A1 d1 K1; apply tself_shift; [reg | exact (tself_r _ _ _ _ _ _ _ _ G (cereg_code _ _ (creg_eval _ _ _ G')) (E1 _ _ K1))]).
    apply teq_el_r with (Rn := Rn); [exact H | exact H0 | exact E1 | | | exact H7].
    + intros sigma A1 d1 A2 d2 K1 K2; apply H4; [exact K1 | exact K2 | reg | reg | right; exact (S1 _ _ _ K1)].
    + intros sigma A1 d1 e K1 Ke; apply (H6 sigma A1 d1 e); [exact K1 | exact Ke | reg | reg | right; exact (S1 _ _ _ K1)].
  - (* neutral codes *)
    destruct H as (e & e' & He & He' & Hu).
    assert (E1 : forall sigma A1 delta1 A1' delta1', ccode (ceval t rho delta) sigma A1 delta1 ->
              ccode (ceval t' rho' delta') sigma A1' delta1' ->
              teq j A1 (ccode_env (ceval t rho delta) sigma) delta1
                A1' (ccode_env (ceval t' rho' delta') sigma) delta1' (Rs sigma)).
    { intros sigma A1 d1 A1' d1' K1 K1'; apply H2; [exact K1 | exact K1' | reg | reg |].
      destruct K as [K | K]; [left; exact (tself_ne _ _ _ _ _ G He K _ _ _ K1)
                             | right; exact (tself_ne _ _ _ _ _ G' He' K _ _ _ K1')]. }
    (* Where one side reads a code, so does the other. *)
    assert (C1 : forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
              exists A1' delta1', ccode (ceval t' rho' delta') sigma A1' delta1').
    { intros sigma A1 d1 K1; destruct (H0 sigma) as [(e1 & _ & He1 & _ & _) | (_ & _ & A1' & d1' & _ & K1')];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G)) He1 K1) | exists A1', d1'; exact K1']. }
    assert (C1' : forall sigma A1' delta1', ccode (ceval t' rho' delta') sigma A1' delta1' ->
              exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1).
    { intros sigma A1' d1' K1'; destruct (H0 sigma) as [(e1 & e1' & _ & He1' & _) | (A1 & d1 & _ & _ & K1 & _)];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G')) He1' K1') | exists A1, d1; exact K1]. }
    assert (S1 : forall sigma s A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
              tself j A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1)).
    { intros sigma s A1 d1 K1; destruct (C1 _ _ _ K1) as (A1' & d1' & K1').
      apply tself_shift; [reg | exact (tself_of _ _ _ _ _ _ _ _ (E1 _ _ _ _ _ K1 K1') (cereg_code _ _ (creg_eval _ _ _ G)) (cereg_code _ _ (creg_eval _ _ _ G')))]. }
    assert (S1' : forall sigma s A1' delta1', ccode (ceval t' rho' delta') sigma A1' delta1' ->
              tself j A1' (cenv_shift s (ccode_env (ceval t' rho' delta') sigma)) (dcomp s delta1')).
    { intros sigma s A1' d1' K1'; destruct (C1' _ _ _ K1') as (A1 & d1 & K1).
      apply tself_shift; [reg | exact (tself_r _ _ _ _ _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ G)) (cereg_code _ _ (creg_eval _ _ _ G')) (E1 _ _ _ _ _ K1 K1'))]. }
    apply teq_ne with (Rs := Rs) (Rq := Rq) (Rq' := Rq'); [exists e, e'; split; [exact He | split; assumption]
      | exact H0 | exact E1 | exact H3 | exact H4 | | exact H7 | | | | exact H14 | exact H15].
    + intros sigma s A1 d1 A2 d2 K1 K2; apply H6; [exact K1 | exact K2 | reg | reg | right; exact (S1 _ _ _ _ K1)].
    + intros sigma s A1 d1 A2 d2 K1 K2; apply H9; [exact K1 | exact K2 | reg | reg | right; exact (S1' _ _ _ _ K1)].
    + intros sigma s A1 d1 e1 K1 Ke; apply (H11 sigma s A1 d1 e1); [exact K1 | exact Ke | reg | reg | right; exact (S1 _ _ _ _ K1)].
    + intros sigma s A1 d1 e1 K1 Ke; apply (H13 sigma s A1 d1 e1); [exact K1 | exact Ke | reg | reg | right; exact (S1' _ _ _ _ K1)].
Qed.

(** * Examples *)

(** [bool] at any level is [bool] at the level [0]. *)
Example teq_lower_bool l rho delta rho' delta' R : cereg rho -> cereg rho' ->
  teq l TBool rho delta TBool rho' delta' R -> teq 0 TBool rho delta TBool rho' delta' R.
Proof.
  intros G G' D; apply (teq_lower l); [exact D | exact G | exact G' |].
  left; exists bool_rel; apply teq_bool, releq_refl.
Qed.
