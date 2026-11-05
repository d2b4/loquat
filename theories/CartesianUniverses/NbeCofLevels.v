(** C4's completeness model under the cofinal order at every level
    (NbePerCof.v): the relation at a universe respects cofinal
    equivalence, so the relations at the universes of every level do,
    and a derivation of [teq] moves to cofinally equivalent
    environments. Part (n3d6a2) of C4's Norm (docs/plans/c4-norm.md).
    Part (n3d8e2) adds [unat] at cofinally equivalent computations
    ([unat_cof]).

    Source: Written here, following C3's NbeCofinal.v (CartesianCircle),
    whose universe-free [cper] needs no such induction; the induction on
    the level follows [uels_laws] (NbePerLaws.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerCof, CartesianUniverses.NbePerLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerLaws.
From Loquat.CartesianUniverses Require Export NbePerCof.

(** * The universe *)

Section Univ.

Variable l : nat.

Hypothesis U_cof : forall j, j < l -> ccofx (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.
Let U_ext : forall j, j < l -> cext (uels l j) := fun j Hj => proj2 (uels_laws l j Hj).

(** Codes related at a universe stay related at cofinally equivalent
    computations, each read at a pointwise equal stage, with their
    decodings moved by [teq_cof] and [teq_mv]. *)
Lemma univ_rel_cof : ccofx (univ_rel (teq l)).
Proof.
  intros c c' d d' (Cc & Cc' & H) Ec Ec' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [exact (ccne_cle _ _ _ _ (proj1 Ec) He) | exact (ccne_cle _ _ _ _ (proj1 Ec') He')].
  - destruct (ccode_cle _ _ _ _ _ (proj1 Ec) Hc) as (d2 & Hd & S).
    destruct (ccode_cle _ _ _ _ _ (proj1 Ec') Hc') as (d2' & Hd' & S').
    right; exists A, d2, A', d2', R; split; [exact Hd | split; [exact Hd' |]].
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cc)) as G.
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cc')) as G'.
    pose proof (cereg_ren xi _ (cereg_code _ sigma Rd)) as G1.
    pose proof (cereg_ren xi _ (cereg_code _ sigma Rd')) as G1'.
    apply (teq_mv l (uels l) U_creg U_ext _ _ _ _ _ _ _ _ _ _ _
             (proj1 (teq_cof l (uels l) U_creg U_ext U_cof _ _ _ _ _ _ _ D G G') _ _ G1 G1'
                (cenv_cof_ren _ _ _ (cenv_cof_code _ _ _ Ec)) (cenv_cof_ren _ _ _ (cenv_cof_code _ _ _ Ec'))));
      [exact G1 | exact G1' | exact G1 | exact G1' | apply ceenv_refl | exact S
      | apply ceenv_refl | exact S'].
Qed.

(** The codes of a computation persist and are natural at a cofinally
    equivalent one, which reads them at pointwise equal stages, with
    their decodings moved by [teq_cof] and [teq_mv]. *)
Lemma unat_cof c d : creg c -> creg d -> ccof c d -> unat (teq l) c -> unat (teq l) d.
Proof.
  intros Cc Cd Ec (P & N & Q & Hh); split; [| split; [| split; [| exact (cheads_cle _ _ (proj2 Ec) Hh)]]].
  - intros sigma B1 e1 K s; destruct (ccode_cle _ _ _ _ _ (proj2 Ec) K) as (f1 & H1 & _).
    exact (cread_cle _ _ _ (proj1 Ec) (P _ _ _ H1 s)).
  - intros xi sigma s B1 e1 B2 e2 K1 K2.
    destruct (ccode_cle _ _ _ _ _ (proj2 Ec) K1) as (f1 & H1 & S1).
    destruct (ccode_cle _ _ _ _ _ (proj2 Ec) K2) as (f2 & H2 & S2).
    destruct (N xi _ _ _ _ _ _ H1 H2) as (R & D); exists R.
    pose proof (cereg_ren xi _ (cereg_code _ (dcomp s sigma) Cc)) as G.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cc))) as G'.
    pose proof (cereg_ren xi _ (cereg_code _ (dcomp s sigma) Cd)) as G1.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cd))) as G1'.
    apply (teq_mv l (uels l) U_creg U_ext _ _ _ _ _ _ _ _ _ _ _
             (proj1 (teq_cof l (uels l) U_creg U_ext U_cof _ _ _ _ _ _ _ D G G') _ _ G1 G1'
                (cenv_cof_ren _ _ _ (cenv_cof_code _ _ _ Ec))
                (cenv_cof_ren _ _ _ (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ Ec)))));
      [exact G1 | exact G1' | exact G1 | exact G1' | apply ceenv_refl | apply seq_sym, S2
      | apply ceenv_refl | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
  - intros xi sigma s B1 e1 y K1 Ky.
    destruct (ccode_cle _ _ _ _ _ (proj2 Ec) K1) as (f1 & H1 & S1).
    destruct (Q xi _ _ _ _ _ H1 (ccne_cle _ _ _ _ (proj2 Ec) Ky)) as (R & D); exists R.
    pose proof (fun _ : nat => creg_ren xi _ (creg_shift (dcomp s sigma) _ Cc)) as G.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cc))) as G'.
    pose proof (fun _ : nat => creg_ren xi _ (creg_shift (dcomp s sigma) _ Cd)) as G1.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cd))) as G1'.
    apply (teq_mv l (uels l) U_creg U_ext _ _ _ _ _ _ _ _ _ _ _
             (proj1 (teq_cof l (uels l) U_creg U_ext U_cof _ _ _ _ _ _ _ D G G') _ _ G1 G1'
                (cenv_cof_ren xi _ _ (cenv_cof_shift (dcomp s sigma) _ _ (cenv_cof_const _ _ Ec)))
                (cenv_cof_ren _ _ _ (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ Ec)))));
      [exact G1 | exact G1' | exact G1 | exact G1' | apply ceenv_refl | apply seq_refl
      | apply ceenv_refl | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
Qed.

(** Codes that read back alike as well, since a computation below a
    regular one reads back as it does, and whose codes persist and are
    natural. *)
Lemma urel_cof : ccofx (urel l (teq l)).
Proof.
  intros c c' d d' (H & B & Nc & Nc' & K) Ec Ec' Rd Rd'; split; [exact (univ_rel_cof _ _ _ _ H Ec Ec' Rd Rd') |].
  split; [| split; [exact (unat_cof _ _ (proj1 H) Rd Ec Nc) | split; [exact (unat_cof _ _ (proj1 (proj2 H)) Rd' Ec' Nc') |]]].
  2:{ split; [exact (ukel_cof _ _ _ (proj1 H) Rd (proj1 Ec) (proj2 Ec) (proj1 K))
      | exact (ukel_cof _ _ _ (proj1 (proj2 H)) Rd' (proj1 Ec') (proj2 Ec') (proj2 K))]. }
  intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split;
    [exact (urb_le _ _ _ _ (cmono_at xi sigma _ Rd) (cle_ren _ _ _ (cle_shift _ _ _ (proj1 Ec))) Ht)
    | exact (urb_le _ _ _ _ (cmono_at xi sigma _ Rd') (cle_ren _ _ _ (cle_shift _ _ _ (proj1 Ec'))) Ht')].
Qed.

End Univ.

(** * At every level *)

Theorem uels_cof l j : j < l -> ccofx (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - apply urel_cof; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_cof_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall rho1 rho1', cereg rho1 -> cereg rho1' -> cenv_cof rho rho1 -> cenv_cof rho' rho1' ->
     teq l A rho1 delta A' rho1' delta' R) /\ ccofx R.
Proof.
  apply teq_cof; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)
    | intros j Hj; apply (uels_cof l j Hj)].
Qed.

(** * Examples *)

(** The codes of the types of the level [0] are related to their
    cofinal equivalents. *)
Example univ_rel_0_cof : ccofx (univ_rel (teq 0)).
Proof. apply univ_rel_cof; intros j Hj; lia. Qed.
