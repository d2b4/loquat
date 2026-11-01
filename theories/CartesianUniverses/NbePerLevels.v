(** The laws of the levels of C4's completeness model (NbePer.v): the
    relation [uels l j] at the universe [TU j] is [urel j (teq j)]
    for [j] below [l], and empty from [l] on; the equality of type
    closures [teq_] is monotone in its level and in the relations at
    the universes below it, so that [teq] is cumulative. Part (n3d3)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_cumu] and [per_univ_elem_cumu_ge] prove cumulativity
    by induction on the derivation. Departure: McTT's universe relation
    is [per_univ] at every lower level by its definition; C4's [uels]
    is a fixpoint on the level, so [uels_lt] proves it, and the
    induction carries a change of the relations at the universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePer, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbePer.

(** * Equal relations *)

Lemma releq_sym R R' : releq R R' -> releq R' R.
Proof. intros H c c'; symmetry; apply H. Qed.

Lemma releq_trans R R' R'' : releq R R' -> releq R' R'' -> releq R R''.
Proof. intros H H' c c'; rewrite (H c c'); apply H'. Qed.

(** * The relations at the universes *)

(** Below the level, the relation at [TU j] relates codes whose
    decodings are equal at the level [j], and that read back alike. *)
Lemma uels_lt l j : j < l -> releq (uels l j) (urel j (teq j)).
Proof.
  induction l as [|l IH]; intros Hj; [lia |]; cbn.
  destruct (Nat.eqb_spec j l) as [-> | Hne]; [apply releq_refl |].
  apply IH; lia.
Qed.

(** From the level on, the relation at [TU j] is empty. *)
Lemma uels_ge l j c c' : l <= j -> ~ uels l j c c'.
Proof.
  induction l as [|l IH]; intros Hj; cbn; [tauto |].
  destruct (Nat.eqb_spec j l) as [-> | Hne]; [lia |].
  apply IH; lia.
Qed.

(** The relation at [TU j] is the same at every level above [j]. *)
Lemma uels_cumu l l' j : j < l -> l <= l' -> releq (uels l j) (uels l' j).
Proof.
  intros Hj Hl; apply (releq_trans _ _ _ (uels_lt l j Hj)).
  apply releq_sym, uels_lt; lia.
Qed.

(** * Cumulativity *)

(** The equality of type closures holds at a higher level, with
    relations at the universes equal to the given ones below the
    given level. *)
Lemma teq_mono l U A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R ->
  forall l' U', l <= l' -> (forall j, j < l -> releq (U j) (U' j)) ->
  teq_ l' U' A rho delta A' rho' delta' R.
Proof.
  induction 1; intros l' U' Hl HU.
  all: try solve [econstructor; eauto].
  apply teq_univ; [lia |].
  apply (releq_trans _ _ _ H0), HU; assumption.
Qed.

(** [teq] is cumulative. *)
Lemma teq_cumu l l' A rho delta A' rho' delta' R :
  l <= l' -> teq l A rho delta A' rho' delta' R -> teq l' A rho delta A' rho' delta' R.
Proof.
  intros Hl H; apply (teq_mono _ _ _ _ _ _ _ _ _ H _ _ Hl).
  intros j Hj; apply uels_cumu; assumption.
Qed.

Lemma teq_cumu_max_l l l' A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> teq (max l l') A rho delta A' rho' delta' R.
Proof. apply teq_cumu; lia. Qed.

Lemma teq_cumu_max_r l l' A rho delta A' rho' delta' R :
  teq l' A rho delta A' rho' delta' R -> teq (max l l') A rho delta A' rho' delta' R.
Proof. apply teq_cumu; lia. Qed.

(** * Examples *)

(** The universe [TU 0], a type at the level [1], is one at every
    higher level, with the same relation. *)
Example teq_univ_0_cumu l rho delta rho' delta' :
  1 <= l -> teq l (TU 0) rho delta (TU 0) rho' delta' (urel 0 (teq 0)).
Proof. intros Hl; apply (teq_cumu 1); [assumption | apply teq_univ_0]. Qed.

(** At the level [2], the relation at [TU 1] relates codes whose
    decodings are equal at the level [1], and that read back alike. *)
Example uels_2_1 : releq (uels 2 1) (urel 1 (teq 1)).
Proof. apply uels_lt; lia. Qed.
