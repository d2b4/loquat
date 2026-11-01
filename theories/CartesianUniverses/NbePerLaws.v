(** The laws of C4's equality of type closures at every level
    (NbePer.v): the relations at the universes ([uels]) are PERs and
    hold of regular computations pointwise equal to related ones, by
    induction on the level, so that symmetry, transitivity and
    extensionality hold of [teq] at every level. Part (n3d4e) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_sym] and [per_univ_elem_trans] are proved by one
    induction ([per_univ_elem_ind]) whose case at a universe uses the
    laws at the level below. Departures: C4's [uels] is a fixpoint on
    the level (NbePer.v), so the laws at the universes come by
    induction on the level, from the laws of [teq_] given those below
    the level (NbePerSym.v, NbePerTransitivity.v and NbePerExt.v); and
    the codes that one computation reads at two fuels decode alike only
    up to pointwise equal stages ([ccode_unique]), so transitivity at a
    universe moves a derivation along them by extensionality.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerExt, CartesianUniverses.NbePerTransitivity,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbePerExt NbePerTransitivity.

(** A computation monotone in the fuel reads at a stage codes of one
    decoding, at pointwise equal stages. *)
Lemma ccode_unique c sigma A delta A' delta' : cmono c ->
  ccode c sigma A delta -> ccode c sigma A' delta' -> A = A' /\ seq delta delta'.
Proof.
  intros M (m & r & H) (m' & r' & H').
  destruct (Nat.le_ge_cases m m') as [L | L]; pose proof (M _ _ L sigma) as Q; rewrite H, H' in Q;
    destruct (rle_code_inv _ _ _ _ Q) as (r2 & d2 & E & S); injection E; intros; subst;
    split; [reflexivity | assumption | reflexivity | apply seq_sym; assumption].
Qed.

(** * The relation at a universe *)

Section Univ.

Variable l : nat.

Hypothesis U_per : forall j, j < l -> per (uels l j).
Hypothesis U_ext : forall j, j < l -> cext (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.

Lemma univ_rel_per : per (univ_rel (teq l)).
Proof.
  split.
  - intros c c' (Cc & Cc' & H); split; [exact Cc' | split; [exact Cc |]]; intros xi sigma.
    destruct (H xi sigma) as [(e & He & He') | (A & d & A' & d' & R & Hc & Hc' & D)].
    + left; exists e; split; assumption.
    + right; exists A', d', A, d, R; split; [exact Hc' | split; [exact Hc |]].
      exact (proj1 (teq_sym l (uels l) U_creg U_per _ _ _ _ _ _ _ D
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc)))
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'))))).
  - intros c c' c'' (Cc & Cc' & H) (_ & Cc'' & H'); split; [exact Cc | split; [exact Cc'' |]]; intros xi sigma.
    destruct (H xi sigma) as [(e & He & He') | (A & d & A' & d' & R & Hc & Hc' & D)],
      (H' xi sigma) as [(e2 & He2 & He2') | (A2 & d2 & A2' & d2' & R2 & Hc2 & Hc2' & D2)].
    + left; exists e; split; [exact He |].
      rewrite (ccne_unique _ _ _ _ (creg_mono _ Cc') He' He2); exact He2'.
    + destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc') He' Hc2).
    + destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc') He2 Hc').
    + destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cc') Hc' Hc2) as [<- S].
      right; exists A, d, A2', d2', R; split; [exact Hc | split; [exact Hc2' |]].
      (* The second derivation, moved to the stage of the first's right
         closure. *)
      assert (D3 : teq l A' (cenv_ren xi (ccode_env c' sigma)) d'
                     A2' (cenv_ren xi (ccode_env c'' sigma)) d2' R2)
        by (apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D2
                            (cereg_ren _ _ (cereg_code _ _ Cc')) (cereg_ren _ _ (cereg_code _ _ Cc''))));
            [apply cereg_ren, cereg_code, Cc' | apply cereg_ren, cereg_code, Cc'' | apply ceenv_refl
            | apply seq_sym, S | apply ceenv_refl | apply seq_refl]).
      exact (teq_trans l (uels l) U_creg U_per _ _ _ _ _ _ _ D
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc)))
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'))) _ _ _ _ D3
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'')))).
Qed.

Lemma univ_rel_cext : cext (univ_rel (teq l)).
Proof.
  intros c c' d d' (Cc & Cc' & H) Ec Ec' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [exact (ccne_ext _ _ _ _ Ec He) | exact (ccne_ext _ _ _ _ Ec' He')].
  - destruct (ccode_ext _ _ _ _ _ Ec Hc) as (d2 & Hd & S), (ccode_ext _ _ _ _ _ Ec' Hc') as (d2' & Hd' & S').
    right; exists A, d2, A', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D
                    (cereg_ren _ _ (cereg_code _ _ Cc)) (cereg_ren _ _ (cereg_code _ _ Cc'))));
      [apply cereg_ren, cereg_code, Rd | apply cereg_ren, cereg_code, Rd' | apply ceenv_ren, ceenv_code, Ec
      | exact S | apply ceenv_ren, ceenv_code, Ec' | exact S'].
Qed.

End Univ.

(** * At every level *)

Theorem uels_laws l j : j < l -> per (uels l j) /\ cext (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - split; [apply univ_rel_per | apply univ_rel_cext]; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_sym_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  teq l A' rho' delta' A rho delta R /\ per R.
Proof. apply teq_sym; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

Corollary teq_trans_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  forall A'' rho'' delta'' R', teq l A' rho' delta' A'' rho'' delta'' R' -> cenv_mono rho'' ->
  teq l A rho delta A'' rho'' delta'' R.
Proof. apply teq_trans; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

Corollary teq_ext_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall rho1 delta1 rho1' delta1', cereg rho1 -> cereg rho1' ->
     ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
     teq l A rho1 delta1 A' rho1' delta1' R) /\ cext R.
Proof. apply teq_ext; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

(** * Examples *)

(** The codes of the types of the level [0] form a PER. *)
Example univ_rel_0_per : per (univ_rel (teq 0)).
Proof. apply univ_rel_per; intros j Hj; lia. Qed.
