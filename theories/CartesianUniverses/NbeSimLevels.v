(** C4's completeness model under similarity at every level
    (NbePerSim.v): the relation at a universe respects similarity in
    either direction, so the relations at the universes of every level
    do, and a derivation of [teq] moves to similar closures. Part
    (n3d6b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeSim.v (CartesianCircle),
    whose universe-free [cper] needs no such induction; the induction on
    the level follows [uels_cof] (NbeCofLevels.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerSim, CartesianUniverses.NbePerLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerLaws.
From Loquat.CartesianUniverses Require Export NbePerSim.

(** * The universe *)

Section Univ.

Variable l : nat.

Hypothesis U_sim : forall j, j < l -> csimx (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.

(** Codes related at a universe stay related at similar computations,
    which read similar codes, with their decodings moved by
    [teq_sim]. *)
Lemma univ_rel_sim : csimx (univ_rel (teq l)).
Proof.
  intros b c c' d d' (Cc & Cc' & H) Ed Ed' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [apply (dccne _ _ _ _ _ Ed), He | apply (dccne _ _ _ _ _ Ed'), He'].
  - destruct (dcode _ _ _ _ _ _ Ed Hc) as (A2 & d2 & Hd).
    destruct (dcode _ _ _ _ _ _ Ed' Hc') as (A2' & d2' & Hd').
    right; exists A2, d2, A2', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_sim l (uels l) U_creg U_sim _ _ _ _ _ _ _ D
                    (cereg_ren xi _ (cereg_code _ sigma Cc)) (cereg_ren xi _ (cereg_code _ sigma Cc'))) b);
      [apply cereg_ren, cereg_code, Rd | apply cereg_ren, cereg_code, Rd' | |];
      apply dclo_ren, dclo_code; assumption.
Qed.

(** Similar computations read back alike at a universe. *)
Lemma urb_sim j c d t : csim c d -> urb j c t <-> urb j d t.
Proof.
  intros H; split; intros (m & E); exists m;
    [rewrite <- (readback_sim _ _ _ _ _ _ (H m)) | rewrite (readback_sim _ _ _ _ _ _ (H m))]; exact E.
Qed.

Lemma urb_dsim j b c d t : dsim b d c -> urb j c t -> urb j d t.
Proof. destruct b; simpl; intros H; [apply (proj2 (urb_sim _ _ _ _ H)) | apply (proj1 (urb_sim _ _ _ _ H))]. Qed.

(** Codes that read back alike as well. *)
Lemma urel_sim : csimx (urel l (teq l)).
Proof.
  intros b c c' d d' (H & B) Ed Ed' Rd Rd'; split; [exact (univ_rel_sim _ _ _ _ _ H Ed Ed' Rd Rd') |].
  intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split;
    [exact (urb_dsim _ _ _ _ _ (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed)) Ht)
    | exact (urb_dsim _ _ _ _ _ (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed')) Ht')].
Qed.

End Univ.

(** * At every level *)

Theorem uels_sim l j : j < l -> csimx (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - apply urel_sim; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_sim_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dclo b X rX dX A rho delta -> dclo b X' rX' dX' A' rho' delta' ->
     teq l X rX dX X' rX' dX' R) /\ csimx R.
Proof. apply teq_sim; [intros j _; apply uels_creg | intros j Hj; apply (uels_sim l j Hj)]. Qed.

(** * Examples *)

(** The codes of the types of the level [0] are related to similar
    codes. *)
Example univ_rel_0_sim : csimx (univ_rel (teq 0)).
Proof. apply univ_rel_sim; intros j Hj; lia. Qed.
