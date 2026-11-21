(** The completeness of LevelEntail.v's split, for D5-Lvl (part (l5d3a)
    of docs/plans/d5-levels.md): for any constraints [C], [entails_split
    C k e1 e2] holds whenever every assignment meeting [C] puts [e1 + k]
    below [e2] ([entails_split_complete]), so that it decides that
    entailment ([entails_split_iff]), [centails] decides a constraint
    ([centails_iff]) and [lentails_dec] the side condition of level
    substitution ([lentails_dec_iff]). Each branch of the split is a
    list of constraints whose right sides are single atoms, so
    LevelEntailComplete.v's [entails_k_complete] applies to it, and an
    assignment meeting a branch meets [C], since the branch puts every
    atom of each right side below the one it chose.
    Example: under [u ≤ v], [max(u, v)] equals [v] ([centails_max_le]),
    and under no constraint [u ≤ v] fails ([centails_le_vars]).

    Source: Written here, from the split of the scratch file
    `LevelSplit.v` of the experiment docs/experiments/level-variables.md
    (batch 5), whose note leaves its completeness open ("What stays
    open").

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia Bool PeanoNat.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelAtoms LevelEntail
  LevelEntailComplete.

Import ListNotations.

(** * The branches *)

Lemma lnf_alvl a : lnf (alvl a) = [a].
Proof.
  destruct a as [[x|] k]; unfold alvl; cbn [fst snd]; [| reflexivity].
  induction k as [|k IH]; [reflexivity |].
  rewrite Nat.iter_succ; cbn [lnf]; rewrite IH; reflexivity.
Qed.

(** A branch's right sides are atoms. *)
Lemma branch1_single_right p a q : In q (branch1 p a) -> snd q = alvl a.
Proof.
  intros [<- | Hq]; [reflexivity |].
  apply in_map_iff in Hq as (b & <- & _); reflexivity.
Qed.

Lemma branches_single_right P B q : In B (branches P) -> In q B ->
  exists a, snd q = alvl a.
Proof.
  revert B; induction P as [|p P IH]; intros B HB Hq.
  - destruct HB as [<- | []]; destruct Hq.
  - cbn [branches fold_right] in HB; fold (branches P) in HB.
    apply in_flat_map in HB as (a & _ & HB); apply in_map_iff in HB as (B' & <- & HB').
    apply in_app_or in Hq as [Hq | Hq].
    + exists a; exact (branch1_single_right p a q Hq).
    + exact (IH B' HB' Hq).
Qed.

(** An assignment meeting a branch meets the inequalities it splits. *)
Lemma branches_psat s P B : In B (branches P) -> psat s B -> psat s P.
Proof.
  revert B; induction P as [|p P IH]; intros B HB HsB.
  - intros q [].
  - cbn [branches fold_right] in HB; fold (branches P) in HB.
    apply in_flat_map in HB as (a & Ha & HB); apply in_map_iff in HB as (B' & <- & HB').
    assert (Hin : forall q, In q (branch1 p a) -> leval s (fst q) <= leval s (snd q))
      by (intros q Hq; apply HsB, in_or_app; left; exact Hq).
    intros q [<- | Hq].
    + pose proof (Hin _ (or_introl eq_refl)) as Hl.
      cbn [fst snd] in Hl; rewrite leval_alvl in Hl.
      destruct (lnf_attained s (snd p)) as (b & Hb & Eb).
      assert (Hba : In (alvl b, alvl a) (branch1 p a))
        by (right; apply in_map_iff; exists b; split; [reflexivity | exact Hb]).
      pose proof (Hin _ Hba) as Hb'.
      cbn [fst snd] in Hb'; rewrite !leval_alvl in Hb'.
      pose proof (lnf_le s _ _ Ha); lia.
    + apply (IH B' HB'); [| exact Hq].
      intros q' Hq'; apply HsB, in_or_app; right; exact Hq'.
Qed.

(** An assignment meeting the inequalities of [C] meets [C]. *)
Lemma cles_csat s C : psat s (flat_map cles C) -> csat s C.
Proof.
  intros H c Hc.
  assert (Hq : forall q, In q (cles c) -> leval s (fst q) <= leval s (snd q))
    by (intros q Hq; apply H, in_flat_map; exists c; split; assumption).
  destruct c; cbn in Hq |- *.
  - specialize (Hq _ (or_introl eq_refl)); cbn in Hq; lia.
  - exact (Hq _ (or_introl eq_refl)).
  - pose proof (Hq _ (or_introl eq_refl)); pose proof (Hq _ (or_intror (or_introl eq_refl)));
      cbn in *; lia.
Qed.

(** * Completeness *)

Theorem entails_split_complete C k e1 e2 :
  (forall s, csat s C -> leval s e1 + k <= leval s e2) -> entails_split C k e1 e2 = true.
Proof.
  intros Hall; unfold entails_split; apply forallb_forall; intros B HB.
  apply entails_k_complete.
  - intros c Hc; apply in_map_iff in Hc as (q & <- & Hq).
    destruct (branches_single_right _ _ _ HB Hq) as (a & Ea).
    unfold single_right, single; cbn [fst snd]; rewrite Ea, lnf_alvl; reflexivity.
  - intros s Hs; apply Hall, cles_csat, (branches_psat s _ B HB).
    intros q Hq; apply (Hs (CLe (fst q) (snd q))), in_map_iff; exists q; split; [reflexivity | exact Hq].
Qed.

Corollary entails_split_iff C k e1 e2 :
  entails_split C k e1 e2 = true <-> (forall s, csat s C -> leval s e1 + k <= leval s e2).
Proof. split; [exact (entails_split_sound C k e1 e2) | exact (entails_split_complete C k e1 e2)]. Qed.

Theorem centails_iff C c : centails C c = true <-> (forall s, csat s C -> csat1 s c).
Proof.
  split; [exact (centails_sound C c) |].
  intros H; destruct c; cbn [centails].
  - apply entails_split_complete; intros s Hs; specialize (H s Hs); cbn in H; lia.
  - apply entails_split_complete; intros s Hs; specialize (H s Hs); cbn in H; lia.
  - apply andb_true_iff; split; apply entails_split_complete; intros s Hs;
      specialize (H s Hs); cbn in H; lia.
Qed.

Theorem lentails_dec_iff C' th C : lentails_dec C' th C = true <-> lentails C' th C.
Proof.
  split; [exact (lentails_dec_sound C' th C) |].
  intros H; unfold lentails_dec; apply forallb_forall; intros c Hc.
  apply centails_iff; intros s Hs; apply csat1_csub, (H s Hs c Hc).
Qed.

(** * Examples *)

(** Under [u ≤ v], [max(u, v)] is [v]. *)
Example centails_max_le :
  centails [CLe (LVar 0) (LVar 1)] (CEq (LMax (LVar 0) (LVar 1)) (LVar 1)) = true.
Proof. vm_compute; reflexivity. Qed.

(** With no constraint, [u ≤ v] fails at some assignment, so the
    decision says no. *)
Example centails_le_vars : centails [] (CLe (LVar 0) (LVar 1)) = false.
Proof. vm_compute; reflexivity. Qed.
