(** Toward the laws of C5's completeness model under stages (NbePer.v),
    at the types C5 adds to C4's: the relations at the natural numbers,
    the empty type and the unit type hold of the shifts of related
    computations; the clauses [sum_at] and [id_at] and the heads they
    read move from a composite shift to two shifts; and a decision
    without hypotheses stays true at later stages and is unchanged by
    reassociating composite stages, over C1a-Conj's cofibrations. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeShiftLaws.v
    (CartesianUniverses), whose [bool_rel_shift] the laws at the
    natural numbers and the empty type follow, and C1a's
    StageDecisions.v (CartesianInterval), whose [decide_dcomp] and
    [decide_assoc] are stated here over C1a-Conj's cofibrations, by the
    same proofs.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeShiftLaws.
Import ListNotations.

(** * Decisions along stages *)

Lemma decide_dcomp a tau delta :
  decide [] (csubst delta a) = true -> decide [] (csubst (dcomp tau delta) a) = true.
Proof.
  intros H; apply decide_complete.
  change (csubst (dcomp tau delta) a) with (csubst (fun n => dsubst tau (delta n)) a).
  rewrite <- csubst_comp; exact (entails_subst [] _ (decide_sound _ _ H) tau).
Qed.

Lemma decide_assoc a sigma tau delta :
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = decide [] (csubst (dcomp (dcomp sigma tau) delta) a).
Proof. rewrite (csubst_ext _ _ a (seq_sym _ _ (dcomp_assoc sigma tau delta))); reflexivity. Qed.

(** * The relations at the natural numbers, the empty type and the unit type *)

Lemma cnumeric_shift tau c : creg c -> cnumeric c -> cnumeric (comp_shift tau c).
Proof.
  intros Cc (Nc & Sc & W); split; [intros m sigma; apply Nc | split].
  - intros sigma s t Ht; destruct (Sc _ s t Ht) as (t' & Ht' & St).
    exists t'; split; [| exact St].
    apply (cnf_seq c (dcomp s (dcomp sigma tau))); [exact Cc | apply seq_dcomp_assoc; apply seq_refl | exact Ht'].
  - exact (nwf_shift _ tau (fun s s' t E H => cnf_seq c s s' t Cc E H) W).
Qed.

Lemma nat_rel_shift tau c c' : nat_rel c c' -> nat_rel (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & Nc & Nc' & H).
  split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  split; [apply cnumeric_shift; assumption | split; [apply cnumeric_shift; assumption |]].
  intros sigma; exact (H (dcomp sigma tau)).
Qed.

Lemma empty_rel_shift tau c c' : empty_rel c c' -> empty_rel (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & Nc & Nc' & H).
  split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  split; [intros m sigma; apply Nc | split; [intros m sigma; apply Nc' |]].
  intros sigma; exact (H (dcomp sigma tau)).
Qed.

Lemma unit_rel_shift tau c c' : unit_rel c c' -> unit_rel (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & H); split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  intros sigma; exact (H (dcomp sigma tau)).
Qed.

(** * Sums and identity types under two shifts *)

Lemma comp_eq_ren_shift_comp xi sigma tau c : creg c ->
  comp_eq (cren xi (comp_shift (dcomp sigma tau) c)) (cren xi (comp_shift sigma (comp_shift tau c))).
Proof. intros Cc; apply comp_eq_ren, comp_eq_sym, comp_eq_shift_comp, Cc. Qed.

Lemma sum_at_shift_comp RA RB xi sigma tau c c' : cext RA -> cext RB -> creg c -> creg c' ->
  sum_at RA RB (cren xi (comp_shift (dcomp sigma tau) c)) (cren xi (comp_shift (dcomp sigma tau) c')) ->
  sum_at RA RB (cren xi (comp_shift sigma (comp_shift tau c))) (cren xi (comp_shift sigma (comp_shift tau c'))).
Proof.
  intros XA XB Cc Cc' H; apply (sum_at_ext _ _ _ _ _ _ XA XB H);
    [apply comp_eq_ren_shift_comp, Cc | apply comp_eq_ren_shift_comp, Cc'
    | apply creg_ren, creg_shift, creg_shift, Cc | apply creg_ren, creg_shift, creg_shift, Cc'].
Qed.

Lemma id_at_shift_comp RP xi sigma tau c c' : cext RP -> creg c -> creg c' ->
  id_at RP (cren xi (comp_shift (dcomp sigma tau) c)) (cren xi (comp_shift (dcomp sigma tau) c')) ->
  id_at RP (cren xi (comp_shift sigma (comp_shift tau c))) (cren xi (comp_shift sigma (comp_shift tau c'))).
Proof.
  intros XP Cc Cc' H; apply (id_at_ext _ _ _ _ _ XP H);
    [apply comp_eq_ren_shift_comp, Cc | apply comp_eq_ren_shift_comp, Cc'
    | apply creg_ren, creg_shift, creg_shift, Cc | apply creg_ren, creg_shift, creg_shift, Cc'].
Qed.

Lemma cidp_shift_comp sigma tau c cf : creg c ->
  cidp (comp_shift sigma (comp_shift tau c)) cf -> cidp (comp_shift (dcomp sigma tau) c) cf.
Proof. intros Cc; apply cidp_ext, comp_eq_shift_comp, Cc. Qed.
