(** C5's completeness model under the cofinal order (NbePer.v): a
    derivation of [teq_] moves to cofinally equivalent environments
    with the same relation, and that relation holds of regular
    computations cofinally equivalent to related ones, given that the
    relations at the universes below the level are regular and do the
    same. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerCof.v
    (CartesianUniverses), whose header gives the source and technique.
    The cases of C5's new types are new, after those of [teq_ext]
    (NbePerExt.v), with NbeCofSumId.v's laws in place of pointwise
    equality's.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeCofS1 NbeShiftCodes.
From Loquat.CartesianTarget Require Import NbeRegularRead NbeCofSumId.
Import ListNotations.

(** A relation respects cofinal equivalence when it holds of regular
    computations cofinally equivalent to related ones. *)
Definition ccofx (R : crel) : Prop := cresp ccof R.

(** Cofinal equivalence of the computations and environments the
    clauses of [teq_] build, with their regularity. *)
Ltac cof := repeat first [assumption | apply ccof_refl | apply cenv_cof_refl | apply ccof_app |
  apply ccof_ren | apply ccof_shift | apply ccof_fst | apply ccof_snd | apply ccof_papp |
  apply ccof_unglue_eval | apply ccof_eval | apply cenv_cof_ren | apply cenv_cof_shift |
  apply cenv_cof_ccons | apply cenv_cof_code | apply cenv_cof_cne | apply cereg_ren |
  apply cereg_shift | apply cereg_ccons | apply cereg_code | apply creg_eval | apply creg_fst |
  apply creg_snd | apply cereg_cne | apply creg_app | apply creg_ren | apply creg_shift |
  apply creg_papp | apply creg_reflect | apply creg_unglue | apply ccof_snd_at | apply creg_snd_at |
  apply creg_out | apply creg_idpath | apply ccof_out | apply ccof_idpath].

Section Cof.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Local Notation teq_mv := (teq_mv l U U_creg U_ext).

Theorem teq_cof A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall rho1 rho1', cereg rho1 -> cereg rho1' -> cenv_cof rho rho1 -> cenv_cof rho' rho1' ->
     teq_ l U A rho1 delta A' rho1' delta' R) /\ ccofx R.
Proof.
  induction 1; intros Gr Gr'.
  - split; [intros; apply teq_bool, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply bool_rel_cof, Hc.
  - split; [intros; apply teq_s1, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply s1_rel_cof, Hc.
  - split; [intros; apply teq_nat, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply nat_rel_cof, Hc.
  - split; [intros; apply teq_empty, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply empty_rel_cof, Hc.
  - split; [intros; apply teq_unit, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply unit_rel_cof, Hc.
  - split; [intros; apply teq_univ; assumption | apply (cresp_releq _ _ _ H0), U_cof, H].
  - (* Π *)
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H2; [exact Ha | reg | reg]).
    clear H2; split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
      * intros xi sigma; apply H0; cof.
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply HB; [exact Ha | cof ..].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hf) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]].
      intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (proj2 (HB _ _ _ _ Ha) _ _ _ _ (Hf _ _ _ _ Ha)); cof.
  - (* Σ *)
    destruct (IHteq_ Gr Gr') as [MA0 XA0]; clear IHteq_.
    assert (CA0 : forall a a', RA0 a a' -> creg a /\ creg a')
      by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ H _ _ Ha)).
    assert (HB0 : forall a a', RA0 a a' -> _)
      by (intros a a' Ha; destruct (CA0 _ _ Ha); apply H1; [exact Ha | reg | reg]).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H2 xi sigma) _ _ Ha)).
    pose proof (fun xi sigma => H3 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H5; [exact Ha | reg | reg]).
    clear H1 H3 H5; split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB).
      * apply MA0; assumption.
      * intros a a' Ha; destruct (CA0 _ _ Ha); apply HB0; [exact Ha | cof ..].
      * intros xi sigma; apply HA; cof.
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply HB; [exact Ha | cof ..].
      * intros xi sigma a a' Ha e' He'; destruct (CA _ _ _ _ Ha).
        apply (proj2 (HB _ _ _ _ Ha) _ _ _ _ (H6 _ _ _ _ Ha _ He'));
          [apply ccof_reflect; cof; apply seq_refl | apply ccof_reflect; cof; apply seq_refl | reg | reg].
      * intros c c'; rewrite (H7 c c'); pose proof (cenv_cof_sym _ _ E1) as E2.
        split; intros (Cc & Cc' & Ha & Hb & Hn & Hs); (do 4 (split; [assumption |])); (split; [| exact Hs]);
          intros d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2);
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          (apply (proj2 (HB _ _ _ _ Ha2) _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'));
           [apply ccof_reflect; [cof | cof | cof | apply seq_refl] | apply ccof_refl | reg | reg]).
    + apply (cresp_releq _ _ _ H7); intros c c' d d' (Cc & Cc' & Ha & Hb & Hn & Hs) Ec Ec' Rd Rd'.
      assert (Ha' : RA0 (cfst d) (cfst d')) by (apply (XA0 _ _ _ _ Ha); cof).
      destruct (CA0 _ _ Ha) as [Ca Ca'], (CA0 _ _ Ha') as [Da Da'].
      (* The family's relation at the first components, by irrelevance
         against its derivation moved to those of [d] and [d']. *)
      assert (K : teq_ l U B (ccons (cfst d) rho) delta B' (ccons (cfst d') rho') delta'
                    (RB0 (cfst c) (cfst c')))
        by (apply (proj1 (HB0 _ _ Ha)); cof).
      assert (Q : releq (RB0 (cfst c) (cfst c')) (RB0 (cfst d) (cfst d')))
        by exact (teq_irrel l U _ _ _ _ _ _ _ U_creg K (cereg_mono _ (cereg_ccons _ _ Da Gr)) l U _ _ _ _
                    (H0 _ _ Ha') (cereg_mono _ (cereg_ccons _ _ Da' Gr')) (fun j _ _ => releq_refl _)).
      split; [exact Rd | split; [exact Rd' | split; [exact Ha' | split; [| split]]]].
      * apply Q, (proj2 (HB0 _ _ Ha) _ _ _ _ Hb); cof.
      * intros d0 xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2).
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ ccof c0 d0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & C0 & R0).
        destruct (proj2 E0 m) as (m2 & Q0); pose proof (Q0 sigma) as Q1; rewrite Hm in Q1.
        destruct (rle_ne_inv _ _ _ _ _ Q1) as (r2 & d2 & Hm2 & S2).
        apply (proj2 (HB _ _ _ _ Ha2) _ _ _ _ (Hn c0 xi sigma m2 A1 B1 r2 d2 e Hc0 Hm2 a a' Ha2 e' He'));
          [apply ccof_refl | | reg | reg].
        apply ccof_reflect; [cof | cof | | apply seq_sym, S2].
        apply cenv_cof_ccons; [cof .. | apply ccof_refl |].
        apply cenv_cof_ren, cenv_cof_cne, E0.
      * intros d0 xi sigma a Hd Ha2.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ ccof c0 d0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0 & R0'); destruct (CA _ _ _ _ Ha2) as [Ca2 Cf].
        assert (Ha3 : RA xi sigma a (cfst (cren xi (comp_shift sigma c0))))
          by (apply (proj2 (HA xi sigma) _ _ _ _ Ha2); [apply ccof_refl | apply ccof_sym; cof | cof | cof]).
        assert (Q2 : releq (RB xi sigma a (cfst (cren xi (comp_shift sigma c0))))
                       (RB xi sigma a (cfst (cren xi (comp_shift sigma d0))))).
        { assert (M1 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by cof.
          assert (M2 : cereg (ccons (cfst (cren xi (comp_shift sigma d0))) (cenv_ren xi (cenv_shift sigma rho'))))
            by cof.
          exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (H4 _ _ _ _ Ha3) (cereg_mono _ M1) l U _ _ _ _
                   (H4 _ _ _ _ Ha2) (cereg_mono _ M2) (fun j _ _ => releq_refl _)). }
        apply Q2, (proj2 (HB _ _ _ _ Ha3) _ _ _ _ (Hs c0 xi sigma a Hc0 Ha3)); cof.
  - (* paths *)
    destruct (IHteq_1 Gr Gr') as [M0 X0], (IHteq_2 Gr Gr') as [M1 X1]; clear IHteq_1 IHteq_2.
    pose proof (fun sigma r => H0 sigma r (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HA.
    clear H0; split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1).
      * intros sigma r; apply HA; cof.
      * apply M0; cof.
      * apply M1; cof.
      * apply (X0 _ _ _ _ H3); cof.
      * apply (X1 _ _ _ _ H4); cof.
      * intros c c'; rewrite (H5 c c'); pose proof (cenv_cof_sym _ _ E1) as E2.
        split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1'); (do 3 (split; [assumption |]));
          (split; [apply (X0 _ _ _ _ P0) | split; [apply (X0 _ _ _ _ P0') |
                   split; [apply (X1 _ _ _ _ P1) | apply (X1 _ _ _ _ P1')]]]); cof.
    + apply (cresp_releq _ _ _ H5); intros c c' d d' (Cc & Cc' & Hp & P0 & P0' & P1 & P1') Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros sigma r; apply (proj2 (HA sigma r) _ _ _ _ (Hp sigma r)); cof.
      * split; [apply (X0 _ _ _ _ P0) | split; [apply (X0 _ _ _ _ P0') |
          split; [apply (X1 _ _ _ _ P1) | apply (X1 _ _ _ _ P1')]]]; cof.
  - (* sums *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HB.
    clear H0 H2; split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      pose proof (cenv_cof_sym _ _ E1) as E2.
      apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB).
      * intros xi sigma; apply HA; cof.
      * intros xi sigma; apply HB; cof.
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hn); (do 3 (split; [assumption |]));
          intros d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He';
          destruct (Hn d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He') as [Ha Hb];
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          (split; [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ Ha) | apply (proj2 (HB xi (dcomp tau sigma)) _ _ _ _ Hb)]);
          first [apply ccof_refl | apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) _ _ _ _ (H4 xi sigma e' He'));
          first [apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
      * intros xi sigma e' He'; apply (proj2 (HB xi sigma) _ _ _ _ (H5 xi sigma e' He'));
          first [apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs & Hn) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros xi sigma;
          apply (sum_at_cof _ _ _ _ _ _ (proj2 (HA xi sigma)) (proj2 (HB xi sigma)) (Hs xi sigma)); cof.
      * intros d0 xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He'.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ ccof c0 d0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & C0 & R0).
        destruct (proj2 E0 m) as (m2 & Q0); pose proof (Q0 sigma) as Q1; rewrite Hm in Q1.
        destruct (rle_ne_inv _ _ _ _ _ Q1) as (r2 & d2 & Hm2 & S2).
        destruct (Hn c0 xi sigma tau m2 A1 B1 r2 d2 e Hc0 Hm2 e' He') as [Ha Hb].
        split; [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ Ha) | apply (proj2 (HB xi (dcomp tau sigma)) _ _ _ _ Hb)];
          first [apply ccof_refl
                | apply ccof_reflect;
                  [cof | cof | apply cenv_cof_ren, cenv_cof_shift, cenv_cof_cne, E0
                  | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | cof].
  - (* identity types *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HP.
    clear H0 H2; split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      pose proof (cenv_cof_sym _ _ E1) as E2.
      apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP).
      * intros xi sigma; apply HA; cof.
      * intros xi sigma; apply HP; cof.
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hp & Hn); (do 3 (split; [assumption |])); split.
        -- intros d xi sigma cf Hd Hcf s r Hsat.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat)); cof.
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (H01 & H11 & He).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
             | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
             first [apply ccof_refl | apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
        -- intros d xi sigma cf Hd Hcf s r Hsat.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat)); cof.
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (H01 & H11 & He).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
             | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
             first [apply ccof_refl | apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
      * intros xi sigma; apply (proj2 (HA xi sigma) _ _ _ _ (H4 xi sigma)); cof.
      * intros xi sigma; apply (proj2 (HA xi sigma) _ _ _ _ (H5 xi sigma)); cof.
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) _ _ _ _ (H6 xi sigma e' He'));
          first [apply ccof_reflect; [cof | cof | cof | apply seq_refl] | cof].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs & Hp & Hn) Ec Ec' Rd Rd'.
      assert (Pick : forall d0, d0 = d \/ d0 = d' ->
                exists c0, (c0 = c \/ c0 = c') /\ ccof c0 d0 /\ creg c0 /\ creg d0)
        by (intros d0 Hd; destruct Hd as [-> | ->];
            [exists c; split; [left; reflexivity | split; [| split]; assumption]
            | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
      split; [exact Rd | split; [exact Rd' | split; [| split]]].
      * intros xi sigma; apply (id_at_cof _ _ _ _ _ (proj2 (HP xi sigma)) (Hs xi sigma)); cof.
      * intros d0 xi sigma cf Hd Hcf s r Hsat.
        destruct (Pick d0 Hd) as (c0 & Hc0 & E0 & C0 & R0).
        apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _
                 (Hp c0 xi sigma cf Hc0
                    (cidp_cle _ _ _ (proj2 (ccof_shift sigma _ _ E0)) Hcf) s r Hsat));
          cof.
      * intros d0 xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
        destruct (Pick d0 Hd) as (c0 & Hc0 & E0 & C0 & R0).
        destruct (proj2 E0 m) as (m2 & Q0); pose proof (Q0 sigma) as Q1; rewrite Hm in Q1.
        destruct (rle_ne_inv _ _ _ _ _ Q1) as (r2 & d2 & Hm2 & S2).
        destruct (Hn c0 xi sigma tau m2 A1 a01 a11 r2 d2 e Hc0 Hm2) as (H01 & H11 & He).
        split; [| split; [| intros e' He']];
          [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
          | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
          first [apply ccof_refl
                | apply ccof_reflect; [cof | cof | apply cenv_cof_ren, cenv_cof_shift, cenv_cof_cne, E0 | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | apply ccof_eval_seq; [cof | cof | apply cenv_cof_ren, cenv_cof_shift, cenv_cof_cne, E0 | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | cof].
  - (* Glue types off their cofibration *)
    destruct (IHteq_ Gr Gr') as [MB0 XB0]; clear IHteq_.
    pose proof (fun sigma => H4 sigma (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HB.
    pose proof (fun sigma Hs => H6 sigma Hs (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HT.
    pose proof (fun sigma s Hs => H8 sigma s Hs (cereg_shift s _ (cereg_shift sigma _ Gr))
                                    (cereg_shift s _ (cereg_shift sigma _ Gr'))) as HT2.
    pose proof (fun sigma Hs => H16 sigma Hs (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HE.
    assert (CT : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
                 forall x x', RT sigma x x' -> creg x /\ creg x')
      by (intros sigma Hs x x' Hx; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H5 sigma Hs) _ _ Hx)).
    clear H4 H6 H8; split.
    + intros rho1 rho1' G1 G1' E1 E1'; pose proof (cenv_cof_sym _ _ E1) as E2.
      apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE);
        [exact H | exact H0 | exact H1 | | | | | | | | | | | |].
      * apply MB0; assumption.
      * intros sigma; apply HB; cof.
      * intros sigma Hs; apply HT; cof.
      * intros sigma s Hs; apply HT2; cof.
      * intros sigma Hs x x' Hx; destruct (CT _ Hs _ _ Hx).
        apply (proj2 (HB sigma) _ _ _ _ (H9 sigma Hs x x' Hx)); cof.
      * apply (clause_move ccof ccof RB0 (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ XB0 XB0 ccof_sym); [intros c0 C0; cbv beta; split; [cof | split; reg] .. | intros c0 c0' HP; exact HP | exact H10].
      * apply (clause_move ccof ccof RB0 (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ XB0 XB0 ccof_sym); [intros c0 C0; cbv beta; split; [cof | split; reg] .. | intros c0 c0' HP; exact HP | exact H11].
      * intros sigma c c' Hs; revert c c'.
        apply (clause_move ccof ccof (RB sigma)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma)) (proj2 (HB sigma)) ccof_sym); [intros c0 C0; cbv beta; split; [cof | split; reg] .. |
          intros c0 c0' HP; exact HP | exact (fun c c' => H12 sigma c c' Hs)].
      * intros sigma c c' Hs; revert c c'.
        apply (clause_move ccof ccof (RB sigma)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma)) (proj2 (HB sigma)) ccof_sym); [intros c0 C0; cbv beta; split; [cof | split; reg] .. |
          intros c0 c0' HP; exact HP | exact (fun c c' => H13 sigma c c' Hs)].
      * intros c c'; rewrite (H14 c c').
        split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split; [| exact Ht]]]);
          apply (XB0 _ _ _ _ Hb); cof.
      * intros sigma Hs; apply HE; cof.
      * intros sigma Hs; apply (proj2 (HE sigma Hs) _ _ _ _ (H17 sigma Hs)); cof.
    + apply (cresp_releq _ _ _ H14); intros c c' d d' (Cc & Cc' & Hb & Ht) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * apply (XB0 _ _ _ _ Hb); cof.
      * intros sigma Hs; apply (proj2 (HT sigma Hs) _ _ _ _ (Ht sigma Hs)); cof.
  - (* Glue types on their cofibration *)
    destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros rho1 rho1' G1 G1' E1 E1'.
    apply teq_glue_l; [exact H | apply K; assumption].
  - destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros rho1 rho1' G1 G1' E1 E1'.
    apply teq_glue_r; [apply (lhead_cof _ _ _ _ (cereg_mono _ Gr) (proj2 E1) H) | exact H0 |
      apply K; assumption].
  - (* decodings: a code read in a cofinal environment is read at a
       pointwise equal stage *)
    pose proof (proj1 H) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H1 _ _ Hc (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr'))].
    intros rho1 rho1' G1 G1' E1 E1'.
    pose proof (ccof_eval t _ _ delta Gr G1 E1) as CE; destruct CE as [Lt Ft].
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [| | | | exact (cheads_cle _ _ Ft H6)].
    + exact (ccodes_cle _ _ Lt H).
    + intros A2 d2 Hc2; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H1 _ _ Hc3 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr') _ _ (cereg_code _ _ (creg_eval _ _ _ G1)) G1'
                  (cenv_cof_code _ _ _ (Logic.conj Lt Ft)) E1'));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S3 | apply ceenv_refl | apply seq_refl].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H3 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ G1)) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1)))
                  (cenv_cof_code _ _ _ (Logic.conj Lt Ft)) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Lt Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma A2 d2 x Hc2 Hx; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H5 _ _ _ _ Hc3 (ccne_cle _ _ _ _ Ft Hx) (cereg_shift _ _ Gr)
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_shift _ _ G1) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1)))
                  (cenv_cof_shift _ _ _ E1) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Lt Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S3]].
  - pose proof (proj1 H0) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H2 _ _ Hc Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))))].
    intros rho1 rho1' G1 G1' E1 E1'.
    pose proof (ccof_eval t' _ _ delta' Gr' G1' E1') as CE; destruct CE as [Lt Ft].
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact (lhead_cof _ _ _ _ (cereg_mono _ Gr) (proj2 E1) H) | | | | | exact (cheads_cle _ _ Ft H7)].
    + exact (ccodes_cle _ _ Lt H0).
    + intros A2 d2 Hc2; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H2 _ _ Hc3 Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))) _ _ G1 (cereg_code _ _ (creg_eval _ _ _ G1'))
                  E1 (cenv_cof_code _ _ _ (Logic.conj Lt Ft))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl | apply seq_sym, S3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H4 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ G1')) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1')))
                  (cenv_cof_code _ _ _ (Logic.conj Lt Ft)) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Lt Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma A2 d2 x Hc2 Hx; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (H6 _ _ _ _ Hc3 (ccne_cle _ _ _ _ Ft Hx) (cereg_shift _ _ Gr')
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) _ _
                  (cereg_shift _ _ G1') (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1')))
                  (cenv_cof_shift _ _ _ E1') (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Lt Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S3]].
  - (* neutral codes *)
    split.
    + intros rho1 rho1' G1 G1' E1 E1'.
      pose proof (ccof_eval t _ _ delta Gr G1 E1) as CE; destruct CE as [Et Ft].
      pose proof (ccof_eval t' _ _ delta' Gr' G1' E1') as CE'; destruct CE' as [Et' Ft'].
      apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); [| | | | | | | | | | eapply cheads_cle; [exact Ft | assumption]
        | eapply cheads_cle; [exact Ft' | assumption]].
      * destruct H as (e & e' & He & He' & E); exists e, e'.
        split; [exact (ccne_cle _ _ _ _ Et He) | split; [exact (ccne_cle _ _ _ _ Et' He') | exact E]].
      * intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E) | (A1 & d1 & A1' & d1' & Hc & Hc')].
        -- left; exists e, e'.
           split; [exact (ccne_cle _ _ _ _ Et He) | split; [exact (ccne_cle _ _ _ _ Et' He') | exact E]].
        -- right; destruct (ccode_cle _ _ _ _ _ Et Hc) as (d2 & Hc2 & _), (ccode_cle _ _ _ _ _ Et' Hc') as (d2' & Hc2' & _).
           exists A1, d2, A1', d2'; split; assumption.
      * intros sigma A1 d1 A1' d1' Hc Hc'.
        destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & S2), (ccode_cle _ _ _ _ _ Ft' Hc') as (d2' & Hc2' & S2').
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
                 (proj1 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                           (cereg_code _ _ (creg_eval _ _ _ Gr'))) _ _
                    (cereg_code _ _ (creg_eval _ _ _ G1)) (cereg_code _ _ (creg_eval _ _ _ G1'))
                    (cenv_cof_code _ _ _ (Logic.conj Et Ft)) (cenv_cof_code _ _ _ (Logic.conj Et' Ft'))));
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S2 | apply ceenv_refl | apply seq_sym, S2'].
      * assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                  (exists e, ccne (ceval t rho1 delta) sigma e))
          by (intros sigma; split; intros (e & He); exists e;
              [exact (ccne_cle _ _ _ _ Et He) | exact (ccne_cle _ _ _ _ Ft He)]).
        assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                  (exists A1 d1, ccode (ceval t rho1 delta) sigma A1 d1)).
        { intros sigma; split; intros (A1 & d1 & Hc);
            [destruct (ccode_cle _ _ _ _ _ Et Hc) as (d2 & Hc2 & _) | destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _)];
            exists A1, d2; exact Hc2. }
        intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
          intros sigma; destruct (Hs sigma) as [Hn Hcd];
          split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
      * intros sigma A1 d1 Hc s; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _).
        exact (creadc_cle _ _ _ Et (H4 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
                 (proj1 (H6 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                           (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                    (cereg_code _ _ (creg_eval _ _ _ G1)) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1)))
                    (cenv_cof_code _ _ _ (Logic.conj Et Ft)) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Et Ft)))));
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma A1 d1 Hc s; destruct (ccode_cle _ _ _ _ _ Ft' Hc) as (d2 & Hc2 & _).
        exact (creadc_cle _ _ _ Et' (H7 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (ccode_cle _ _ _ _ _ Ft' Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft' Hc3) as (d5 & Hc5 & S5).
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
                 (proj1 (H9 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                           (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ G1')) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1')))
                    (cenv_cof_code _ _ _ (Logic.conj Et' Ft')) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Et' Ft')))));
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma s A2 d2 y Hc2 Hy.
        destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4).
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
                 (proj1 (H11 _ _ _ _ _ Hc4 (ccne_cle _ _ _ _ Ft Hy) (cereg_shift _ _ Gr)
                           (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                    (cereg_shift _ _ G1) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1)))
                    (cenv_cof_shift _ _ _ E1) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Et Ft)))));
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma s A2 d2 y Hc2 Hy.
        destruct (ccode_cle _ _ _ _ _ Ft' Hc2) as (d4 & Hc4 & S4).
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
                 (proj1 (H13 _ _ _ _ _ Hc4 (ccne_cle _ _ _ _ Ft' Hy) (cereg_shift _ _ Gr')
                           (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) _ _
                    (cereg_shift _ _ G1') (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ G1')))
                    (cenv_cof_shift _ _ _ E1') (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (Logic.conj Et' Ft')))));
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs) Cd Cd' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]]; intros sigma; destruct (Hs sigma) as [Hn Hcd]; split.
      * intros X; destruct (Hn X) as (x & F & F'); exists x.
        split; [exact (cnf_cle _ _ _ _ (creg_mono _ Rd) (proj1 Cd) F) | exact (cnf_cle _ _ _ _ (creg_mono _ Rd') (proj1 Cd') F')].
      * intros X; pose proof X as (A1 & d1 & Hc).
        destruct (H0 sigma) as [(e & e' & He & He' & _) | (A2 & d2 & A2' & d2' & Hc2 & Hc2')].
        -- destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) He Hc).
        -- apply (proj2 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                    (cereg_code _ _ (creg_eval _ _ _ Gr'))) _ _ _ _ (Hcd X)); cof.
Qed.

End Cof.
