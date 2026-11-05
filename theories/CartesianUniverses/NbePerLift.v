(** The lift of a decoding in C4's completeness model (C4's Norm, part
    (n3d8e6b1), docs/plans/c4-norm.md): a derivation of [teq] stays a
    derivation, with the same relation, when either side, or both, is
    replaced by its lift (Domain.v's [ty_lift]).

    Source: Written here. C3 (CartesianCircle) has no universes. The lift
    of a code [t] reads, from one fuel later, the lift of each code [t]
    reads, at a pointwise equal stage and a cofinal environment, and
    [clift e] for each neutral [e] it reads (NbeLiftReadings.v); a
    neutral's decoding strips its lifts ([unlift]), so the clauses at
    [TEl] move by [teq_cof_lvl] and [teq_ext_lvl]. The other clauses keep their
    relations, and Σ's reflection at the family is related by
    [creflect_rel_lvl] at the lifted family.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeLiftReadings, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia Bool.
From Loquat.CartesianUniverses Require Export NbeLiftReadings NbeCofLevels NbePerLeft NbeCtx
  NbeShiftCodes.
From Loquat.CartesianUniverses Require Import Equivalences.
Import ListNotations.

(** * Moving a derivation *)

(** A derivation moves to cofinal environments at pointwise equal
    stages. *)
Lemma teq_cmv l A rho d A' rho' d' R rho1 d1 rho1' d1' : teq l A rho d A' rho' d' R ->
  cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
  cenv_cof rho rho1 -> seq d d1 -> cenv_cof rho' rho1' -> seq d' d1' -> teq l A rho1 d1 A' rho1' d1' R.
Proof.
  intros D G G' G1 G1' E S E' S'.
  pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D G G') _ _ G1 G1' E E') as D1.
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D1 G1 G1') _ _ _ _ G1 G1' (ceenv_refl _) S (ceenv_refl _) S').
Qed.

Lemma teq_creg_lvl l A rho delta A' rho' delta' R c c' :
  teq l A rho delta A' rho' delta' R -> R c c' -> creg c /\ creg c'.
Proof. intros D; exact (teq_creg l (uels l) (fun j _ => uels_creg l j) _ _ _ _ _ _ _ D c c'). Qed.

(** The type of equivalences lifted is that of the lifted parts. *)
Lemma liftb_equiv b T B : liftb b (equiv T B) = equiv (liftb b T) (liftb b B).
Proof.
  destruct b; [| reflexivity]; unfold liftb, equiv, contractible, hfiber, ty_dshift; cbn [ty_lift].
  repeat first [progress cbn [ty_lift] | rewrite <- ty_ren_lift | rewrite <- ty_dsubst_lift]; reflexivity.
Qed.

(** * The lift of a decoding *)

Theorem teq_lift l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall b b', teq l (liftb b A) rho delta (liftb b' A') rho' delta' R.
Proof.
  unfold teq; induction 1; intros Gr Gr' b b'.
  - rewrite !liftb_bool; apply teq_bool, H.
  - rewrite !liftb_s1; apply teq_s1, H.
  - rewrite !liftb_U; apply teq_univ; assumption.
  - (* Π *)
    rewrite !liftb_pi; apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [intros xi sigma; apply H0; reg | | exact H3].
    intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H xi sigma) Ha).
    apply H2; [exact Ha | reg ..].
  - (* Σ *)
    rewrite !liftb_sigma; apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB).
    + apply IHteq_; assumption.
    + intros a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ H Ha); apply H1; [exact Ha | reg ..].
    + intros xi sigma; apply H3; reg.
    + intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H2 xi sigma) Ha).
      apply H5; [exact Ha | reg ..].
    + intros xi sigma a a' Ha e' He'; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H2 xi sigma) Ha).
      apply (creflect_rel_lvl l); [reg | reg | exact He' | apply H5; [exact Ha | reg ..]].
    + (* Reflection at the lifted family is related to reflection at
         the family, both being related to reflection at the other
         side's. *)
      assert (Q : forall xi sigma a a', RA xi sigma a a' -> forall e', nterm e' -> forall X,
        RB xi sigma a a' (creflect (liftb b B) (ccons a (cenv_ren xi (cenv_shift sigma rho)))
                            (dcomp sigma delta) e') X <->
        RB xi sigma a a' (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e') X).
      { intros xi sigma a a' Ha e' He' X; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H2 xi sigma) Ha).
        assert (Ga : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by reg.
        assert (Ga' : cereg (ccons a' (cenv_ren xi (cenv_shift sigma rho')))) by reg.
        destruct (teq_per _ _ _ _ _ _ _ _ Ga Ga' (H4 _ _ _ _ Ha)) as [Ps Pt].
        pose proof (creflect_rel_lvl l _ _ _ _ _ _ _ e' Ga Ga' He' (H5 _ _ _ _ Ha Ga Ga' b false)) as E1.
        pose proof (Pt _ _ _ E1 (Ps _ _ (H6 _ _ _ _ Ha _ He'))) as E2.
        split; intros HX; [exact (Pt _ _ _ (Ps _ _ E2) HX) | exact (Pt _ _ _ E2 HX)]. }
      intros c c'; rewrite (H7 c c').
      split; intros (Cc & Cc' & Ha & Hb & Hn & Hs); (do 4 (split; [assumption |])); (split; [| exact Hs]);
        intros d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'.
      * apply (proj2 (Q _ _ _ _ Ha2 _ He' _)), (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He').
      * apply (proj1 (Q _ _ _ _ Ha2 _ He' _)), (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He').
  - (* paths *)
    rewrite !liftb_path; apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1);
      [intros sigma r; apply H0; reg | apply IHteq_1; assumption | apply IHteq_2; assumption
      | exact H3 | exact H4 | exact H5].
  - (* Glue types off their cofibration *)
    rewrite !liftb_glue; apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE);
      [exact H | exact H0 | exact H1 | apply IHteq_; assumption | intros sigma; apply H4; reg
      | intros sigma Hs; apply H6; [exact Hs | reg ..] | intros sigma s Hs; apply H8; [exact Hs | reg ..]
      | exact H9 | exact H10 | exact H11 | exact H12 | exact H13 | exact H14
      | intros sigma Hs; rewrite <- !liftb_equiv; apply H16; [exact Hs | reg ..] | exact H17].
  - rewrite !liftb_glue; apply teq_glue_l; [exact H | apply IHteq_; assumption].
  - rewrite !liftb_glue; apply teq_glue_r; [apply lhead_liftb; assumption | exact H0 | apply IHteq_; assumption].
  - (* a code on the left *)
    rewrite liftb_el; apply (teq_el_l _ _ _ _ _ _ _ _ Rn).
    + exact (ccodes_liftb b t rho delta Gr H).
    + intros B1 e1 K; destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H1 _ _ K1 ltac:(reg) Gr' b b'));
        [reg | reg | reg | reg | apply cenv_cof_liftb, Gr | apply seq_sym, S1 | apply cenv_cof_refl | apply seq_refl].
    + intros sigma B1 e1 B2 e2 K K'.
      destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccode_liftb_l b t rho delta Gr _ _ _ K') as (A2 & d2 & -> & K2 & S2).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H3 _ _ _ _ _ K1 K2 ltac:(reg) ltac:(reg) b b));
        [reg | reg | reg | reg | apply cenv_cof_liftb, Gr | apply seq_sym, S2
        | apply cenv_cof_shift, cenv_cof_liftb, Gr | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + intros sigma B1 e1 x K Hx; destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccne_liftb_back b t rho delta Gr _ _ H Hx) as (x' & Hx').
      pose proof (H5 _ _ _ _ K1 Hx' ltac:(reg) ltac:(reg) b b) as K2; rewrite liftb_el in K2.
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ K2);
        [reg | reg | reg | reg | apply cenv_cof_refl | apply seq_refl
        | apply cenv_cof_shift, cenv_cof_liftb, Gr | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + apply cheads_liftb; assumption.
  - (* a code on the right *)
    rewrite liftb_el; apply (teq_el_r _ _ _ _ _ _ _ _ Rn);
      [apply lhead_liftb; assumption | | | | | apply cheads_liftb; assumption].
    + exact (ccodes_liftb b' t' rho' delta' Gr' H0).
    + intros B1 e1 K; destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H2 _ _ K1 Gr ltac:(reg) b b'));
        [reg | reg | reg | reg | apply cenv_cof_refl | apply seq_refl | apply cenv_cof_liftb, Gr' | apply seq_sym, S1].
    + intros sigma B1 e1 B2 e2 K K'.
      destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K') as (A2 & d2 & -> & K2 & S2).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H4 _ _ _ _ _ K1 K2 ltac:(reg) ltac:(reg) b' b'));
        [reg | reg | reg | reg | apply cenv_cof_liftb, Gr' | apply seq_sym, S2
        | apply cenv_cof_shift, cenv_cof_liftb, Gr' | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + intros sigma B1 e1 x K Hx; destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccne_liftb_back b' t' rho' delta' Gr' _ _ H0 Hx) as (x' & Hx').
      pose proof (H6 _ _ _ _ K1 Hx' ltac:(reg) ltac:(reg) b' b') as K2; rewrite liftb_el in K2.
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ K2);
        [reg | reg | reg | reg | apply cenv_cof_refl | apply seq_refl
        | apply cenv_cof_shift, cenv_cof_liftb, Gr' | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
  - (* neutral codes *)
    rewrite !liftb_el; apply (teq_ne _ _ _ _ _ _ _ _ Rs R Rq Rq').
    + destruct H as (e & e' & K & K' & E); exists (tlift b e), (tlift b' e').
      split; [apply ccne_liftb; assumption | split; [apply ccne_liftb; assumption | rewrite !unlift_tlift; exact E]].
    + intros sigma; destruct (H0 sigma) as [(e & e' & K & K' & E) | (A1 & d1 & A1' & d1' & K & K')]; [left | right].
      * exists (tlift b e), (tlift b' e').
        split; [apply ccne_liftb; assumption | split; [apply ccne_liftb; assumption | rewrite !unlift_tlift; exact E]].
      * destruct (ccode_liftb_r b t rho delta Gr _ _ _ K) as (e1 & K1 & _).
        destruct (ccode_liftb_r b' t' rho' delta' Gr' _ _ _ K') as (e1' & K1' & _).
        exists (liftb b A1), e1, (liftb b' A1'), e1'; split; assumption.
    + intros sigma B1 e1 B1' e1' K K'.
      destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K') as (A1' & d1' & -> & K1' & S1').
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H2 _ _ _ _ _ K1 K1' ltac:(reg) ltac:(reg) b b'));
        [reg | reg | reg | reg | | apply seq_sym, S1 | | apply seq_sym, S1']; apply cenv_cof_liftb; assumption.
    + intros x x'; rewrite (H3 x x').
      assert (I : forall sigma,
        ((exists e, ccne (ceval (tlift b t) rho delta) sigma e) <-> (exists e, ccne (ceval t rho delta) sigma e)) /\
        ((exists A d, ccode (ceval (tlift b t) rho delta) sigma A d) <->
           (exists A d, ccode (ceval t rho delta) sigma A d))).
      { intros sigma; split; [| apply ccode_liftb_iff, Gr]; apply ccne_liftb_iff; [exact Gr |].
        destruct (H0 sigma) as [(e & _ & K & _) | (A1 & d1 & _ & _ & K & _)];
          [left; exists e; exact K | right; exists A1, d1; exact K]. }
      split; intros (Cx & Cx' & Hs); (split; [exact Cx |]); (split; [exact Cx' |]); intros sigma;
        destruct (Hs sigma) as [N Q], (I sigma) as [I1 I2]; split; intros X;
        first [apply N, I1, X | apply Q, I2, X].
    + intros sigma B1 e1 K s; destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & _ & K1 & _).
      exact (cread_liftb b t rho delta Gr _ (H4 _ _ _ K1 s)).
    + intros sigma s B1 e1 B2 e2 K K'.
      destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccode_liftb_l b t rho delta Gr _ _ _ K') as (A2 & d2 & -> & K2 & S2).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H6 _ _ _ _ _ _ K1 K2 ltac:(reg) ltac:(reg) b b));
        [reg | reg | reg | reg | apply cenv_cof_liftb, Gr | apply seq_sym, S2
        | apply cenv_cof_shift, cenv_cof_liftb, Gr | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + intros sigma B1 e1 K s; destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & _ & K1 & _).
      exact (cread_liftb b' t' rho' delta' Gr' _ (H7 _ _ _ K1 s)).
    + intros sigma s B1 e1 B2 e2 K K'.
      destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K') as (A2 & d2 & -> & K2 & S2).
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (H9 _ _ _ _ _ _ K1 K2 ltac:(reg) ltac:(reg) b' b'));
        [reg | reg | reg | reg | apply cenv_cof_liftb, Gr' | apply seq_sym, S2
        | apply cenv_cof_shift, cenv_cof_liftb, Gr' | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + intros sigma s B1 e1 x K Kx; destruct (ccode_liftb_l b t rho delta Gr _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      assert (Kx' : exists e, ccne (ceval t rho delta) (dcomp s sigma) e).
      { apply (proj1 (ccne_liftb_iff b t rho delta Gr _
          ltac:(destruct (H0 (dcomp s sigma)) as [(e & _ & Ke & _) | (A3 & d3 & _ & _ & Ke & _)];
                [left; exists e; exact Ke | right; exists A3, d3; exact Ke]))).
        exists x; exact Kx. }
      destruct Kx' as (x' & Kx').
      pose proof (H11 _ _ _ _ _ K1 Kx' ltac:(reg) ltac:(reg) b b) as K2; rewrite liftb_el in K2.
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ K2);
        [reg | reg | reg | reg | apply cenv_cof_refl | apply seq_refl
        | apply cenv_cof_shift, cenv_cof_liftb, Gr | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + intros sigma s B1 e1 x K Kx; destruct (ccode_liftb_l b' t' rho' delta' Gr' _ _ _ K) as (A1 & d1 & -> & K1 & S1).
      assert (Kx' : exists e, ccne (ceval t' rho' delta') (dcomp s sigma) e).
      { apply (proj1 (ccne_liftb_iff b' t' rho' delta' Gr' _
          ltac:(destruct (H0 (dcomp s sigma)) as [(_ & e & _ & Ke & _) | (_ & _ & A3 & d3 & _ & Ke)];
                [left; exists e; exact Ke | right; exists A3, d3; exact Ke]))).
        exists x; exact Kx. }
      destruct Kx' as (x' & Kx').
      pose proof (H13 _ _ _ _ _ K1 Kx' ltac:(reg) ltac:(reg) b' b') as K2; rewrite liftb_el in K2.
      apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ K2);
        [reg | reg | reg | reg | apply cenv_cof_refl | apply seq_refl
        | apply cenv_cof_shift, cenv_cof_liftb, Gr' | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + apply cheads_liftb; assumption.
    + apply cheads_liftb; assumption.
Qed.

Corollary teq_lift_l l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  teq l (ty_lift A) rho delta A' rho' delta' R.
Proof. intros D G G'; exact (teq_lift _ _ _ _ _ _ _ _ D G G' true false). Qed.

Corollary teq_lift_lr l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  teq l (ty_lift A) rho delta (ty_lift A') rho' delta' R.
Proof. intros D G G'; exact (teq_lift _ _ _ _ _ _ _ _ D G G' true true). Qed.

(** * Examples *)

(** The lift of [Π (x : El a). bool], for a code [a], is equal to it. *)
Example teq_lift_pi l a rho delta R :
  teq l (TPi (TEl a) TBool) rho delta (TPi (TEl a) TBool) rho delta R -> cereg rho ->
  teq l (TPi (TEl (clift a)) TBool) rho delta (TPi (TEl a) TBool) rho delta R.
Proof. intros D G; exact (teq_lift_l _ _ _ _ _ _ _ _ D G G). Qed.
