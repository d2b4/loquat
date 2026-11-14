(** Extensionality of C5's equality of type closures (NbePer.v): a
    derivation of [teq_] moves to environments equal pointwise and to
    pointwise equal stages with the same relation, and that relation
    holds of regular computations pointwise equal to related ones,
    given that the relations at the universes below the level are
    regular and do the same. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerExt.v
    (CartesianUniverses), whose header gives the source and technique.
    The cases of C5's new types are new.


    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import FuelLaws EvalStageExt NbeRegularRead.
From Loquat.CartesianTarget Require Export NbeExtSumId NbePerIrrel.
Import ListNotations.

(** Reflection at an environment of regular computations is regular. *)
Lemma creg_reflect A rho delta e : cereg rho -> creg (creflect A rho delta e).
Proof.
  intros H; split.
  - intros m m' Hm; apply vreflect_le; [exact Hm | intros k; apply (proj1 (H k)), Hm | apply seq_refl].
  - intros m; apply reflect_vrel; [intros k; apply (proj2 (H k)) | apply seq_refl].
Qed.

(** A clause of the form of [teq_glue]'s on ungluings, moved along
    maps that send regular computations to regular ones related by [S]
    to their images under the moved maps, for a relation respecting [S]
    and its converse [S']. *)
Lemma clause_move (S S' : comp -> comp -> Prop) (R0 : crel) (h w v h1 w1 v1 : comp -> comp)
    (P P1 : comp -> comp -> Prop) :
  cresp S R0 -> cresp S' R0 -> (forall c d, S c d -> S' d c) ->
  (forall c, creg c -> S (h c) (h1 c) /\ creg (h c) /\ creg (h1 c)) ->
  (forall c, creg c -> S (w c) (w1 c) /\ creg (w c) /\ creg (w1 c)) ->
  (forall c, creg c -> S (v c) (v1 c) /\ creg (v c) /\ creg (v1 c)) ->
  (forall c c', P1 c c' -> P c c') ->
  (forall c c', creg c -> creg c' -> R0 (h c) (h c') -> P c c' -> R0 (w c) (v c')) ->
  forall c c', creg c -> creg c' -> R0 (h1 c) (h1 c') -> P1 c c' -> R0 (w1 c) (v1 c').
Proof.
  intros X X' F Hh Hw Hv HP K c c' Cc Cc' Hc Pc.
  destruct (Hh c Cc) as (Eh & Ch & Ch1), (Hh c' Cc') as (Eh' & Ch' & Ch1').
  destruct (Hw c Cc) as (Ew & Cw & Cw1), (Hv c' Cc') as (Ev & Cv & Cv1).
  apply (X _ _ _ _ (K c c' Cc Cc' (X' _ _ _ _ Hc (F _ _ Eh) (F _ _ Eh') Ch Ch') (HP _ _ Pc)));
    assumption.
Qed.

(** Regularity of the environments the clauses of [teq_] build. *)
Ltac reg := repeat first [assumption | apply cereg_ren | apply cereg_shift | apply cereg_ccons |
  apply cereg_code | apply creg_eval | apply creg_fst | apply creg_snd | apply cereg_cne |
  apply creg_app | apply creg_ren | apply creg_shift | apply creg_papp | apply creg_reflect |
  apply creg_unglue | apply creg_snd_at | apply creg_out | apply creg_idpath].

(** Pointwise equality of the computations, environments and stages
    the clauses of [teq_] build. *)
Ltac ext := repeat first [assumption | apply comp_eq_refl | apply ceenv_refl | apply seq_refl |
  apply comp_eq_app | apply comp_eq_ren | apply comp_eq_shift | apply comp_eq_fst | apply comp_eq_snd |
  apply comp_eq_papp | apply comp_eq_unglue | apply comp_eq_snd_at | apply comp_eq_eval | apply comp_eq_idpath | apply ceenv_ren | apply ceenv_shift |
  apply ceenv_ccons | apply ceenv_code | apply dcomp_seq | apply dscons_seq].

Section Ext.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

Theorem teq_ext A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall rho1 delta1 rho1' delta1', cereg rho1 -> cereg rho1' ->
     ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
     teq_ l U A rho1 delta1 A' rho1' delta1' R) /\ cext R.
Proof.
  induction 1; intros Gr Gr'.
  - split; [intros; apply teq_bool, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply bool_rel_ext, Hc.
  - split; [intros; apply teq_s1, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply s1_rel_ext, Hc.
  - split; [intros; apply teq_nat, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply nat_rel_ext, Hc.
  - split; [intros; apply teq_empty, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply empty_rel_ext, Hc.
  - split; [intros; apply teq_unit, H |].
    apply (cresp_releq _ _ _ H); intros c c' d d' Hc; apply unit_rel_ext, Hc.
  - split; [intros; apply teq_univ; assumption | apply (cresp_releq _ _ _ H0), U_ext, H].
  - (* Π *)
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H2; [exact Ha | reg | reg]).
    clear H2; split.
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
      * intros xi sigma; apply H0; [reg | reg | reg | reg | ext | ext | ext | ext].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply HB; [exact Ha | reg | reg | ext | ext | ext | ext].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hf) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]].
      intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (proj2 (HB _ _ _ _ Ha) _ _ _ _ (Hf _ _ _ _ Ha)); [ext | ext | reg | reg].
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
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      pose proof (ceenv_sym _ _ E1) as E2; pose proof (seq_sym _ _ S1) as S2.
      apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB).
      * apply MA0; assumption.
      * intros a a' Ha; destruct (CA0 _ _ Ha); apply HB0; [exact Ha | reg | reg | ext | ext | ext | ext].
      * intros xi sigma; apply HA; [reg | reg | ext | ext | ext | ext].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply HB; [exact Ha | reg | reg | ext | ext | ext | ext].
      * intros xi sigma a a' Ha e' He'; destruct (CA _ _ _ _ Ha).
        apply (proj2 (HB _ _ _ _ Ha) _ _ _ _ (H6 _ _ _ _ Ha _ He'));
          [apply creflect_ext; ext | apply creflect_ext; ext | reg | reg].
      * intros c c'; rewrite (H7 c c').
        split; intros (Cc & Cc' & Ha & Hb & Hn & Hs); (do 4 (split; [assumption |])); (split; [| exact Hs]);
          intros d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2);
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          apply (proj2 (HB _ _ _ _ Ha2) _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'));
          first [apply comp_eq_refl | apply creflect_ext; ext | reg].
    + apply (cresp_releq _ _ _ H7); intros c c' d d' (Cc & Cc' & Ha & Hb & Hn & Hs) Ec Ec' Rd Rd'.
      assert (Ha' : RA0 (cfst d) (cfst d')) by (apply (XA0 _ _ _ _ Ha); [ext | ext | reg | reg]).
      destruct (CA0 _ _ Ha) as [Ca Ca'], (CA0 _ _ Ha') as [Da Da'].
      (* The family's relation at the first components, by irrelevance
         against its derivation moved to those of [d] and [d']. *)
      assert (K : teq_ l U B (ccons (cfst d) rho) delta B' (ccons (cfst d') rho') delta'
                    (RB0 (cfst c) (cfst c')))
        by (apply (proj1 (HB0 _ _ Ha)); [reg | reg | apply ceenv_ccons; [ext | apply ceenv_refl] | apply seq_refl
           | apply ceenv_ccons; [ext | apply ceenv_refl] | apply seq_refl]).
      assert (Q : releq (RB0 (cfst c) (cfst c')) (RB0 (cfst d) (cfst d')))
        by exact (teq_irrel l U _ _ _ _ _ _ _ U_creg K (cereg_mono _ (cereg_ccons _ _ Da Gr)) l U _ _ _ _
                    (H0 _ _ Ha') (cereg_mono _ (cereg_ccons _ _ Da' Gr')) (fun j _ _ => releq_refl _)).
      split; [exact Rd | split; [exact Rd' | split; [exact Ha' | split; [| split]]]].
      * apply Q, (proj2 (HB0 _ _ Ha) _ _ _ _ Hb); [ext | ext | reg | reg].
      * intros d0 xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2).
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ comp_eq c0 d0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; assumption]
                                         | exists c'; split; [right; reflexivity | split; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0).
        pose proof (E0 m sigma) as Q0; rewrite Hm in Q0.
        destruct (rle_ne_inv _ _ _ _ _ (proj2 Q0)) as (r2 & d2 & Hm2 & S2).
        apply (proj2 (HB _ _ _ _ Ha2) _ _ _ _ (Hn c0 xi sigma m A1 B1 r2 d2 e Hc0 Hm2 a a' Ha2 e' He'));
          [apply comp_eq_refl | | reg | reg].
        apply creflect_ext; [apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_cne, E0] |
          apply seq_sym, S2].
      * intros d0 xi sigma a Hd Ha2.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ comp_eq c0 d0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0 & R0'); destruct (CA _ _ _ _ Ha2) as [Ca2 Cf].
        assert (Ha3 : RA xi sigma a (cfst (cren xi (comp_shift sigma c0))))
          by (apply (proj2 (HA xi sigma) _ _ _ _ Ha2); [apply comp_eq_refl | apply comp_eq_sym; ext | reg | reg]).
        assert (Q2 : releq (RB xi sigma a (cfst (cren xi (comp_shift sigma c0))))
                       (RB xi sigma a (cfst (cren xi (comp_shift sigma d0))))).
        { destruct (CA _ _ _ _ Ha3) as [_ Cf3].
          assert (M1 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by reg.
          assert (M2 : cereg (ccons (cfst (cren xi (comp_shift sigma d0))) (cenv_ren xi (cenv_shift sigma rho'))))
            by reg.
          exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (H4 _ _ _ _ Ha3) (cereg_mono _ M1) l U _ _ _ _
                   (H4 _ _ _ _ Ha2) (cereg_mono _ M2) (fun j _ _ => releq_refl _)). }
        apply Q2, (proj2 (HB _ _ _ _ Ha3) _ _ _ _ (Hs c0 xi sigma a Hc0 Ha3)); [ext | ext | reg | reg].
  - (* paths *)
    destruct (IHteq_1 Gr Gr') as [M0 X0], (IHteq_2 Gr Gr') as [M1 X1]; clear IHteq_1 IHteq_2.
    pose proof (fun sigma r => H0 sigma r (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HA.
    clear H0; split.
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      pose proof (ceenv_sym _ _ E1) as E2; pose proof (seq_sym _ _ S1) as S2.
      apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1).
      * intros sigma r; apply HA; solve [reg | ext].
      * apply M0; solve [reg | ext].
      * apply M1; solve [reg | ext].
      * apply (X0 _ _ _ _ H3); solve [reg | ext].
      * apply (X1 _ _ _ _ H4); solve [reg | ext].
      * intros c c'; rewrite (H5 c c').
        split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1'); (do 3 (split; [assumption |]));
          (split; [apply (X0 _ _ _ _ P0) | split; [apply (X0 _ _ _ _ P0') |
                   split; [apply (X1 _ _ _ _ P1) | apply (X1 _ _ _ _ P1')]]]); solve [reg | ext].
    + apply (cresp_releq _ _ _ H5); intros c c' d d' (Cc & Cc' & Hp & P0 & P0' & P1 & P1') Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros sigma r; apply (proj2 (HA sigma r) _ _ _ _ (Hp sigma r)); solve [reg | ext].
      * split; [apply (X0 _ _ _ _ P0) | split; [apply (X0 _ _ _ _ P0') |
          split; [apply (X1 _ _ _ _ P1) | apply (X1 _ _ _ _ P1')]]]; solve [reg | ext].
  - (* sums *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HB.
    clear H0 H2; split.
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      pose proof (ceenv_sym _ _ E1) as E2; pose proof (seq_sym _ _ S1) as S2.
      apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB).
      * intros xi sigma; apply HA; solve [reg | ext].
      * intros xi sigma; apply HB; solve [reg | ext].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hn); (do 3 (split; [assumption |]));
          intros d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He';
          destruct (Hn d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He') as [Ha Hb];
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          (split; [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ Ha) | apply (proj2 (HB xi (dcomp tau sigma)) _ _ _ _ Hb)]);
          first [apply comp_eq_refl | apply creflect_ext; ext | reg].
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) _ _ _ _ (H4 xi sigma e' He'));
          first [apply creflect_ext; ext | reg].
      * intros xi sigma e' He'; apply (proj2 (HB xi sigma) _ _ _ _ (H5 xi sigma e' He'));
          first [apply creflect_ext; ext | reg].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs & Hn) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros xi sigma; apply (sum_at_ext _ _ _ _ _ _ (proj2 (HA xi sigma)) (proj2 (HB xi sigma)) (Hs xi sigma));
          solve [ext | reg].
      * intros d0 xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He'.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ comp_eq c0 d0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; assumption]
                                         | exists c'; split; [right; reflexivity | split; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0).
        pose proof (E0 m sigma) as Q0; rewrite Hm in Q0.
        destruct (rle_ne_inv _ _ _ _ _ (proj2 Q0)) as (r2 & d2 & Hm2 & S2).
        destruct (Hn c0 xi sigma tau m A1 B1 r2 d2 e Hc0 Hm2 e' He') as [Ha Hb].
        split; [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ Ha) | apply (proj2 (HB xi (dcomp tau sigma)) _ _ _ _ Hb)];
          first [apply comp_eq_refl
                | apply creflect_ext;
                  [apply ceenv_ren, ceenv_shift, ceenv_cne, E0 | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | reg].
  - (* identity types *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HP.
    clear H0 H2; split.
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      pose proof (ceenv_sym _ _ E1) as E2; pose proof (seq_sym _ _ S1) as S2.
      apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP).
      * intros xi sigma; apply HA; solve [reg | ext].
      * intros xi sigma; apply HP; solve [reg | ext].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hp & Hn); (do 3 (split; [assumption |])); split.
        -- intros d xi sigma cf Hd Hcf s r Hsat.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat));
             first [apply comp_eq_refl | solve [ext] | reg].
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (H01 & H11 & He).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
             | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
             first [apply comp_eq_refl | apply creflect_ext; solve [ext] | solve [ext] | reg].
        -- intros d xi sigma cf Hd Hcf s r Hsat.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat));
             first [apply comp_eq_refl | solve [ext] | reg].
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
           assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (H01 & H11 & He).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
             | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
             first [apply comp_eq_refl | apply creflect_ext; solve [ext] | solve [ext] | reg].
      * intros xi sigma; apply (proj2 (HA xi sigma) _ _ _ _ (H4 xi sigma)); first [solve [ext] | reg].
      * intros xi sigma; apply (proj2 (HA xi sigma) _ _ _ _ (H5 xi sigma)); first [solve [ext] | reg].
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) _ _ _ _ (H6 xi sigma e' He'));
          first [apply creflect_ext; ext | reg].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs & Hp & Hn) Ec Ec' Rd Rd'.
      assert (Pick : forall d0, d0 = d \/ d0 = d' ->
                exists c0, (c0 = c \/ c0 = c') /\ comp_eq c0 d0 /\ creg d0)
        by (intros d0 Hd; destruct Hd as [-> | ->];
            [exists c; split; [left; reflexivity | split; assumption]
            | exists c'; split; [right; reflexivity | split; assumption]]).
      split; [exact Rd | split; [exact Rd' | split; [| split]]].
      * intros xi sigma; apply (id_at_ext _ _ _ _ _ (proj2 (HP xi sigma)) (Hs xi sigma)); solve [ext | reg].
      * intros d0 xi sigma cf Hd Hcf s r Hsat.
        destruct (Pick d0 Hd) as (c0 & Hc0 & E0 & R0).
        apply (proj2 (HA xi (dcomp s sigma)) _ _ _ _
                 (Hp c0 xi sigma cf Hc0 (cidp_ext _ _ _ (comp_eq_shift _ _ _ (comp_eq_sym _ _ E0)) Hcf) s r Hsat));
          first [apply comp_eq_refl | solve [ext] | reg].
      * intros d0 xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm.
        destruct (Pick d0 Hd) as (c0 & Hc0 & E0 & R0).
        pose proof (E0 m sigma) as Q0; rewrite Hm in Q0.
        destruct (rle_ne_inv _ _ _ _ _ (proj2 Q0)) as (r2 & d2 & Hm2 & S2).
        destruct (Hn c0 xi sigma tau m A1 a01 a11 r2 d2 e Hc0 Hm2) as (H01 & H11 & He).
        split; [| split; [| intros e' He']];
          [apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H01) | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ H11)
          | apply (proj2 (HA xi (dcomp tau sigma)) _ _ _ _ (He e' He'))];
          first [apply comp_eq_refl
                | apply comp_eq_eval;
                  [apply ceenv_ren, ceenv_shift, ceenv_cne, E0 | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | apply creflect_ext;
                  [apply ceenv_ren, ceenv_shift, ceenv_cne, E0 | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]]
                | reg].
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
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      assert (D : forall sigma, csubst (dcomp sigma delta1) a = csubst (dcomp sigma delta) a)
        by (intros sigma; apply csubst_ext, dcomp_seq; [apply seq_refl | apply seq_sym, S1]).
      assert (D' : forall sigma, csubst (dcomp sigma delta1') a' = csubst (dcomp sigma delta') a')
        by (intros sigma; apply csubst_ext, dcomp_seq; [apply seq_refl | apply seq_sym, S1']).
      assert (D2 : forall sigma s, csubst (dcomp s (dcomp sigma delta1)) a = csubst (dcomp s (dcomp sigma delta)) a)
        by (intros sigma s; apply csubst_ext, dcomp_seq; [apply seq_refl | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]]).
      apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE).
      * rewrite <- (csubst_ext _ _ a S1); exact H.
      * rewrite <- (csubst_ext _ _ a' S1'); exact H0.
      * intros sigma; rewrite D, D'; apply H1.
      * apply MB0; assumption.
      * intros sigma; apply HB; solve [reg | ext].
      * intros sigma Hs; rewrite D in Hs; apply HT; solve [assumption | reg | ext].
      * intros sigma s Hs; rewrite D2 in Hs; apply HT2; solve [assumption | reg | ext].
      * intros sigma Hs x x' Hx; rewrite D in Hs; destruct (CT _ Hs _ _ Hx).
        apply (proj2 (HB sigma) _ _ _ _ (H9 sigma Hs x x' Hx)); solve [reg | ext].
      * apply (clause_move comp_eq comp_eq RB0 (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ XB0 XB0 comp_eq_sym); [intros c0 C0; cbv beta; split; [ext | split; reg] .. | | exact H10].
        intros c0 c0' HP s Hs; apply HP; rewrite D; exact Hs.
      * apply (clause_move comp_eq comp_eq RB0 (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ XB0 XB0 comp_eq_sym); [intros c0 C0; cbv beta; split; [ext | split; reg] .. | | exact H11].
        intros c0 c0' HP s Hs; apply HP; rewrite D; exact Hs.
      * intros sigma c c' Hs; rewrite D in Hs; revert c c'.
        apply (clause_move comp_eq comp_eq (RB sigma)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma)) (proj2 (HB sigma)) comp_eq_sym); [intros c0 C0; cbv beta; split; [ext | split; reg] .. | |
          exact (fun c c' => H12 sigma c c' Hs)].
        intros c0 c0' HP s Hs2; apply HP; rewrite D2; exact Hs2.
      * intros sigma c c' Hs; rewrite D in Hs; revert c c'.
        apply (clause_move comp_eq comp_eq (RB sigma)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma)) (proj2 (HB sigma)) comp_eq_sym); [intros c0 C0; cbv beta; split; [ext | split; reg] .. | |
          exact (fun c c' => H13 sigma c c' Hs)].
        intros c0 c0' HP s Hs2; apply HP; rewrite D2; exact Hs2.
      * intros c c'; rewrite (H14 c c').
        split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split]]);
          [apply (XB0 _ _ _ _ Hb); solve [reg | ext] | intros sigma Hs; apply Ht; rewrite <- D; exact Hs
          | apply (XB0 _ _ _ _ Hb); pose proof (ceenv_sym _ _ E1); pose proof (seq_sym _ _ S1); solve [reg | ext]
          | intros sigma Hs; apply Ht; rewrite D; exact Hs].
      * intros sigma Hs; rewrite D in Hs; apply HE; solve [assumption | reg | ext].
      * intros sigma Hs; rewrite D in Hs; apply (proj2 (HE sigma Hs) _ _ _ _ (H17 sigma Hs)); solve [reg | ext].
    + apply (cresp_releq _ _ _ H14); intros c c' d d' (Cc & Cc' & Hb & Ht) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * apply (XB0 _ _ _ _ Hb); solve [reg | ext].
      * intros sigma Hs; apply (proj2 (HT sigma Hs) _ _ _ _ (Ht sigma Hs)); solve [reg | ext].
  - (* Glue types on their cofibration *)
    destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
    apply teq_glue_l; [rewrite <- (csubst_ext _ _ a S1); exact H | apply K; assumption].
  - destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
    apply teq_glue_r; [apply (lhead_ext _ _ _ _ _ E1 S1 H) | rewrite <- (csubst_ext _ _ a' S1'); exact H0 |
      apply K; assumption].
  - (* decodings *)
    pose proof (proj1 H) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H1 _ _ Hc (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr'))].
    intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
    pose proof (comp_eq_eval t _ _ _ _ (ceenv_sym _ _ E1) (seq_sym _ _ S1)) as Ft.
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [| | | | exact (cheads_ext _ _ Ft H6)].
    + exact (ccodes_ext _ _ (comp_eq_eval t _ _ _ _ E1 S1) H).
    + intros A2 d2 Hc2.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (H1 _ _ Hc3 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr');
        [reg | exact G1' | apply ceenv_code, comp_eq_eval; assumption | apply seq_sym, S3 | exact E1' | exact S1'].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_ext _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (H3 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
               (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))));
        [reg | reg | apply ceenv_code, comp_eq_eval; assumption | apply seq_sym, S5
        | apply ceenv_shift, ceenv_code, comp_eq_eval; assumption
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma A2 d2 e Hc2 He.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4).
      apply (H5 _ _ _ _ Hc4 (ccne_ext _ _ _ _ Ft He) ltac:(reg) ltac:(reg));
        [reg | reg | apply ceenv_shift, E1 | apply dcomp_seq; [apply seq_refl | exact S1]
        | apply ceenv_shift, ceenv_code, comp_eq_eval; assumption
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
  - pose proof (proj1 H0) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H2 _ _ Hc Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))))].
    intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
    pose proof (comp_eq_eval t' _ _ _ _ (ceenv_sym _ _ E1') (seq_sym _ _ S1')) as Ft.
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact (lhead_ext _ _ _ _ _ E1 S1 H) | | | | | exact (cheads_ext _ _ Ft H7)].
    + exact (ccodes_ext _ _ (comp_eq_eval t' _ _ _ _ E1' S1') H0).
    + intros A2 d2 Hc2.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (H2 _ _ Hc3 Gr (cereg_code _ _ (creg_eval _ _ _ Gr')));
        [exact G1 | reg | exact E1 | exact S1 | apply ceenv_code, comp_eq_eval; assumption | apply seq_sym, S3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_ext _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (H4 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
               (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr'))));
        [reg | reg | apply ceenv_code, comp_eq_eval; assumption | apply seq_sym, S5
        | apply ceenv_shift, ceenv_code, comp_eq_eval; assumption
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma A2 d2 e Hc2 He.
      destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4).
      apply (H6 _ _ _ _ Hc4 (ccne_ext _ _ _ _ Ft He) ltac:(reg) ltac:(reg));
        [reg | reg | apply ceenv_shift, E1' | apply dcomp_seq; [apply seq_refl | exact S1']
        | apply ceenv_shift, ceenv_code, comp_eq_eval; assumption
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
  - (* neutral codes *)
    split.
    + intros rho1 delta1 rho1' delta1' G1 G1' E1 S1 E1' S1'.
      pose proof (comp_eq_eval t _ _ _ _ E1 S1) as Et; pose proof (comp_eq_eval t' _ _ _ _ E1' S1') as Et'.
      pose proof (comp_eq_sym _ _ Et) as Ft; pose proof (comp_eq_sym _ _ Et') as Ft'.
      apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); [| | | | | | | | | | eapply cheads_ext; [exact Ft | assumption]
        | eapply cheads_ext; [exact Ft' | assumption]].
      * destruct H as (e & e' & He & He' & E); exists e, e'.
        split; [exact (ccne_ext _ _ _ _ Et He) | split; [exact (ccne_ext _ _ _ _ Et' He') | exact E]].
      * intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E) | (A1 & d1 & A1' & d1' & Hc & Hc')].
        -- left; exists e, e'.
           split; [exact (ccne_ext _ _ _ _ Et He) | split; [exact (ccne_ext _ _ _ _ Et' He') | exact E]].
        -- right; destruct (ccode_ext _ _ _ _ _ Et Hc) as (d2 & Hc2 & _), (ccode_ext _ _ _ _ _ Et' Hc') as (d2' & Hc2' & _).
           exists A1, d2, A1', d2'; split; assumption.
      * intros sigma A1 d1 A1' d1' Hc Hc'.
        destruct (ccode_ext _ _ _ _ _ Ft Hc) as (d2 & Hc2 & S2), (ccode_ext _ _ _ _ _ Ft' Hc') as (d2' & Hc2' & S2').
        apply (H2 _ _ _ _ _ Hc2 Hc2'); [reg | reg | reg | reg | apply ceenv_code, Et | apply seq_sym, S2
          | apply ceenv_code, Et' | apply seq_sym, S2'].
      * assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                  (exists e, ccne (ceval t rho1 delta1) sigma e))
          by (intros sigma; split; intros (e & He); exists e;
              [exact (ccne_ext _ _ _ _ Et He) | exact (ccne_ext _ _ _ _ Ft He)]).
        assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                  (exists A1 d1, ccode (ceval t rho1 delta1) sigma A1 d1)).
        { intros sigma; split; intros (A1 & d1 & Hc);
            [destruct (ccode_ext _ _ _ _ _ Et Hc) as (d2 & Hc2 & _) | destruct (ccode_ext _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _)];
            exists A1, d2; exact Hc2. }
        intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
          intros sigma; destruct (Hs sigma) as [Hn Hcd];
          split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
      * intros sigma A1 d1 Hc s; destruct (ccode_ext _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _).
        exact (creadc_ext _ _ _ Et (H4 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_ext _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
        apply (H6 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                 (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))));
          [reg | reg | apply ceenv_code; assumption | apply seq_sym, S5
          | apply ceenv_shift, ceenv_code; assumption
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma A1 d1 Hc s; destruct (ccode_ext _ _ _ _ _ Ft' Hc) as (d2 & Hc2 & _).
        exact (creadc_ext _ _ _ Et' (H7 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (ccode_ext _ _ _ _ _ Ft' Hc2) as (d4 & Hc4 & S4), (ccode_ext _ _ _ _ _ Ft' Hc3) as (d5 & Hc5 & S5).
        apply (H9 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                 (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr'))));
          [reg | reg | apply ceenv_code; assumption | apply seq_sym, S5
          | apply ceenv_shift, ceenv_code; assumption
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma s A2 d2 e Hc2 He.
        destruct (ccode_ext _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4).
        apply (H11 _ _ _ _ _ Hc4 (ccne_ext _ _ _ _ Ft He) ltac:(reg) ltac:(reg));
          [reg | reg | apply ceenv_shift, E1 | apply dcomp_seq; [apply seq_refl | exact S1]
          | apply ceenv_shift, ceenv_code; assumption
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
      * intros sigma s A2 d2 e Hc2 He.
        destruct (ccode_ext _ _ _ _ _ Ft' Hc2) as (d4 & Hc4 & S4).
        apply (H13 _ _ _ _ _ Hc4 (ccne_ext _ _ _ _ Ft' He) ltac:(reg) ltac:(reg));
          [reg | reg | apply ceenv_shift, E1' | apply dcomp_seq; [apply seq_refl | exact S1']
          | apply ceenv_shift, ceenv_code; assumption
          | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + apply (cresp_releq _ _ _ H3); intros c c' d d' (Cc & Cc' & Hs) Ec Ec' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]]; intros sigma; destruct (Hs sigma) as [Hn Hcd]; split.
      * intros X; destruct (Hn X) as (x & F & F'); exists x.
        split; [exact (cnf_ext _ _ _ _ Ec F) | exact (cnf_ext _ _ _ _ Ec' F')].
      * intros X; pose proof X as (A1 & d1 & Hc).
        destruct (H0 sigma) as [(e & e' & He & He' & _) | (A2 & d2 & A2' & d2' & Hc2 & Hc2')].
        -- destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) He Hc).
        -- apply (proj2 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                    (cereg_code _ _ (creg_eval _ _ _ Gr'))) _ _ _ _ (Hcd X)); solve [reg | ext].
Qed.

End Ext.

(** * Examples *)

(** The relation of functions from [bool] to [bool] holds of regular
    computations pointwise equal to related ones; at the level [0] no
    universe is related. *)
Example teq_pi_bool_cext (rho rho' : cenv) (delta delta' : stage) : cereg rho -> cereg rho' ->
  cext (fun c c' => creg c /\ creg c' /\ forall xi sigma a a', bool_rel a a' ->
    bool_rel (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')).
Proof.
  intros Gr Gr'.
  exact (proj2 (teq_ext 0 (uels 0) (fun j Hj => ltac:(lia)) (fun j Hj => ltac:(lia)) _ _ _ _ _ _ _
    (teq_pi_bool 0 rho delta rho' delta') Gr Gr')).
Qed.
