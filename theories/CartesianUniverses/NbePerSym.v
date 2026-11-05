(** Symmetry of C4's equality of type closures (NbePer.v): a derivation
    of [teq_] swaps into one with the same relation, and that relation
    is symmetric and transitive, at environments monotone in the fuel,
    given that the relations at the universes below the level are
    regular, symmetric and transitive. Part (n3d4c) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_sym] proves symmetry, with the symmetry of the
    element relation, by induction on the derivation, using right
    irrelevance at a family's instances. Departures: McTT's clauses at
    Π and Σ carry [PER] of the domain's relation and C4's do not, so the
    transitivity of the relations joins the induction, as C3's
    NbePerLaws.v (CartesianCircle) proves [cper]'s PER laws with
    [cteq]'s symmetry and transitivity; a family's relations at two related pairs of arguments
    are compared by right irrelevance and by left irrelevance through
    the swapped derivations ([fam_irrel]); and a derivation that
    unfolds its left closure swaps into one that folds its right
    (NbePerUnfold.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerUnfold, CartesianUniverses.NbeS1Laws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbePerUnfold NbeS1Laws.
Import ListNotations.

(** A relation is a PER when it is symmetric and transitive. *)
Definition per (R : crel) : Prop :=
  (forall c c', R c c' -> R c' c) /\ (forall c c' c'', R c c' -> R c' c'' -> R c c'').

Lemma per_releq R R' : releq R R' -> per R' -> per R.
Proof.
  intros E [Hs Ht]; split.
  - intros c c' H; apply E, Hs, E, H.
  - intros c c' c'' H H'; apply E; eapply Ht; apply E; eassumption.
Qed.

(** * At [bool] and the circle *)

Lemma bool_rel_per : per bool_rel.
Proof.
  split.
  - intros c c' (Hc & Hc' & Bc & Bc' & H); do 4 (split; [assumption |]).
    intros sigma; destruct (H sigma) as (t & ? & ?); exists t; split; assumption.
  - intros c c' c'' (Hc & Hc' & Bc & Bc' & H) (_ & Hc'' & _ & Bc'' & H'); do 4 (split; [assumption |]).
    intros sigma; destruct (H sigma) as (t & E & E'), (H' sigma) as (t' & F & F').
    rewrite (cnf_unique _ _ _ _ E' F) in E; exists t'; split; assumption.
Qed.

Lemma s1_rel_per : per s1_rel.
Proof.
  split.
  - intros c c' (Hc & Hc' & H); do 2 (split; [assumption |]).
    intros sigma; apply s1per_sym, H.
  - intros c c' c'' (Hc & _ & H) (_ & Hc'' & H'); do 2 (split; [assumption |]).
    intros sigma; exact (s1per_trans _ _ _ (H sigma) (H' sigma)).
Qed.

Section Sym.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).

(** * The relations of a family *)

(** A family's relations at two pairs of related arguments, the first
    of each related, are equal: by right irrelevance at the same left
    closure, and by left irrelevance, through the swapped derivations,
    at the same right closure. *)
Lemma fam_irrel (RA : crel) (RB : comp -> comp -> crel) B E delta B' E' delta' :
  per RA -> (forall a a', RA a a' -> creg a /\ creg a') -> cenv_mono E -> cenv_mono E' ->
  (forall a a', RA a a' -> teq_ l U B (ccons a E) delta B' (ccons a' E') delta' (RB a a')) ->
  (forall a a', RA a a' -> teq_ l U B' (ccons a' E') delta' B (ccons a E) delta (RB a a')) ->
  forall a a' b b', RA a a' -> RA b b' -> RA a b -> releq (RB a a') (RB b b').
Proof.
  intros [Hs Ht] Hc HE HE' D D' a a' b b' Ha Hb Hab.
  assert (Hab' : RA a b') by (eapply Ht; eassumption).
  assert (M : forall x x', RA x x' -> cenv_mono (ccons x E) /\ cenv_mono (ccons x' E')).
  { intros x x' Hx; destruct (Hc _ _ Hx) as [Cx Cx'].
    split; apply cmono_ccons; (assumption || apply creg_mono; assumption). }
  eapply releq_trans.
  - eapply (teq_irrel l U _ _ _ _ _ _ _ U_creg (D _ _ Ha)); [apply (M _ _ Ha) | exact (D _ _ Hab') |
      apply (M _ _ Hab') | intros; apply releq_refl].
  - eapply (teq_irrel l U _ _ _ _ _ _ _ U_creg (D' _ _ Hab')); [apply (M _ _ Hab') | exact (D' _ _ Hb) |
      apply (M _ _ Hb) | intros; apply releq_refl].
Qed.

(** * Symmetry *)

Theorem teq_sym A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  teq_ l U A' rho' delta' A rho delta R /\ per R.
Proof.
  induction 1; intros Hr Hr'.
  - split; [apply teq_bool, H | exact (per_releq _ _ H bool_rel_per)].
  - split; [apply teq_s1, H | exact (per_releq _ _ H s1_rel_per)].
  - split; [apply teq_univ; assumption | exact (per_releq _ _ H0 (U_per _ H))].
  - (* Π *)
    assert (HA : forall xi sigma,
      teq_ l U A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
        A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma) /\ per (RA xi sigma))
      by (intros; apply H0; mono).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' ->
      teq_ l U B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
        B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a') /\
      per (RB xi sigma a a'))
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H2; [exact Ha | mono | mono]).
    assert (FB : forall xi sigma a a' b b', RA xi sigma a a' -> RA xi sigma b b' -> RA xi sigma a b ->
      releq (RB xi sigma a a') (RB xi sigma b b')).
    { intros xi sigma.
      apply (fam_irrel (RA xi sigma) (RB xi sigma) B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'));
        [apply HA | apply CA | mono | mono | intros; apply H1; assumption | intros; apply HB; assumption]. }
    clear H0 H2.
    split.
    { apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA (fun xi sigma x y => RB xi sigma y x)).
      + intros; apply HA.
      + intros xi sigma a a' Ha; apply HB, (proj1 (proj2 (HA xi sigma))), Ha.
      + intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hf); (split; [exact Cc | split; [exact Cc' |]]);
          intros xi sigma a a' Ha; destruct (HA xi sigma) as [_ [SA TA]];
          apply (FB _ _ _ _ _ _ (SA _ _ Ha) Ha (SA _ _ Ha)), Hf, Ha. }
    { apply (per_releq _ _ H3); split.
      + intros c c' (Cc & Cc' & Hf); split; [exact Cc' | split; [exact Cc |]].
        intros xi sigma a a' Ha; destruct (HA xi sigma) as [_ [SA TA]].
        destruct (HB _ _ _ _ (SA _ _ Ha)) as [_ [SB TB]].
        apply (FB _ _ _ _ _ _ (SA _ _ Ha) Ha (SA _ _ Ha)), SB, Hf, (SA _ _ Ha).
      + intros c c' c'' (Cc & Cc' & Hf) (_ & Cc'' & Hf'); split; [exact Cc | split; [exact Cc'' |]].
        intros xi sigma a a' Ha; destruct (HA xi sigma) as [_ [SA TA]].
        destruct (HB _ _ _ _ Ha) as [_ [SB TB]].
        assert (Ha' : RA xi sigma a' a') by (eapply TA; [apply SA, Ha | exact Ha]).
        eapply TB; [apply Hf, Ha | apply (FB _ _ _ _ _ _ Ha' Ha (SA _ _ Ha)), Hf', Ha']. }
  - (* Σ *)
    destruct (IHteq_ Hr Hr') as [HA0 [SA0 TA0]]; clear IHteq_.
    assert (CA0 : forall a a', RA0 a a' -> creg a /\ creg a')
      by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ H _ _ Ha)).
    assert (HB0 : forall a a', RA0 a a' ->
      teq_ l U B' (ccons a' rho') delta' B (ccons a rho) delta (RB0 a a') /\ per (RB0 a a'))
      by (intros a a' Ha; destruct (CA0 _ _ Ha); apply H1; [exact Ha | mono | mono]).
    assert (FB0 : forall a a' b b', RA0 a a' -> RA0 b b' -> RA0 a b -> releq (RB0 a a') (RB0 b b'))
      by (apply (fam_irrel RA0 RB0 B rho delta B' rho' delta');
          [split; assumption | exact CA0 | exact Hr | exact Hr' | exact H0 | intros; apply HB0; assumption]).
    assert (HA : forall xi sigma,
      teq_ l U A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
        A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma) /\ per (RA xi sigma))
      by (intros; apply H3; mono).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H2 xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' ->
      teq_ l U B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
        B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a') /\
      per (RB xi sigma a a'))
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H5; [exact Ha | mono | mono]).
    assert (FB : forall xi sigma a a' b b', RA xi sigma a a' -> RA xi sigma b b' -> RA xi sigma a b ->
      releq (RB xi sigma a a') (RB xi sigma b b')).
    { intros xi sigma.
      apply (fam_irrel (RA xi sigma) (RB xi sigma) B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'));
        [apply HA | apply CA | mono | mono | intros; apply H4; assumption | intros; apply HB; assumption]. }
    clear H1 H3 H5.
    split.
    { apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 (fun x y => RB0 y x) RA (fun xi sigma x y => RB xi sigma y x)).
      + exact HA0.
      + intros a a' Ha; apply HB0, SA0, Ha.
      + intros; apply HA.
      + intros xi sigma a a' Ha; apply HB, (proj1 (proj2 (HA xi sigma))), Ha.
      + intros xi sigma a a' Ha e' He'; destruct (HA xi sigma) as [_ [SA TA]].
        destruct (HB _ _ _ _ (SA _ _ Ha)) as [_ [SB TB]].
        apply SB, H6; [apply SA, Ha | exact He'].
      + intros c c'; rewrite (H7 c c').
        split; intros (Cc & Cc' & Ha & Hb & Hn & Hs);
          (split; [exact Cc | split; [exact Cc' | split; [exact Ha | split; [| split]]]]).
        * apply (FB0 _ _ _ _ (SA0 _ _ Ha) Ha (SA0 _ _ Ha)), Hb.
        * intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
          destruct (HA xi sigma) as [_ [SA TA]].
          assert (Ha3 : RA xi sigma a' a') by (eapply TA; [apply SA, Ha2 | exact Ha2]).
          destruct (HB _ _ _ _ (SA _ _ Ha2)) as [_ [SB TB]].
          eapply TB; [apply SB, H6; [apply SA, Ha2 | exact He'] |].
          apply (FB _ _ _ _ _ _ Ha3 (SA _ _ Ha2) Ha3), (Hn d xi sigma m A1 B1 rho1 delta1 e Hd Hm _ _ Ha3 e' He').
        * intros d xi sigma a Hd Ha2; destruct (HA xi sigma) as [_ [SA TA]].
          apply (FB _ _ _ _ _ _ Ha2 (SA _ _ Ha2) Ha2), (Hs d xi sigma a Hd Ha2).
        * apply (FB0 _ _ _ _ (SA0 _ _ Ha) Ha (SA0 _ _ Ha)), Hb.
        * intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
          destruct (HA xi sigma) as [_ [SA TA]].
          assert (Ha3 : RA xi sigma a' a') by (eapply TA; [apply SA, Ha2 | exact Ha2]).
          destruct (HB _ _ _ _ Ha2) as [_ [SB TB]].
          eapply TB; [apply H6; [exact Ha2 | exact He'] |].
          apply (FB _ _ _ _ _ _ Ha2 Ha3 Ha2), (Hn d xi sigma m A1 B1 rho1 delta1 e Hd Hm _ _ Ha3 e' He').
        * intros d xi sigma a Hd Ha2; destruct (HA xi sigma) as [_ [SA TA]].
          apply (FB _ _ _ _ _ _ (SA _ _ Ha2) Ha2 (SA _ _ Ha2)), (Hs d xi sigma a Hd Ha2). }
    { apply (per_releq _ _ H7); split.
      + intros c c' (Cc & Cc' & Ha & Hb & Hn & Hs);
          split; [exact Cc' | split; [exact Cc | split; [apply SA0, Ha | split; [| split]]]].
        * destruct (HB0 _ _ Ha) as [_ [SB TB]].
          apply (FB0 _ _ _ _ (SA0 _ _ Ha) Ha (SA0 _ _ Ha)), SB, Hb.
        * intros d xi sigma m A1 B1 rho1 delta1 e Hd; apply Hn; tauto.
        * intros d xi sigma a Hd; apply Hs; tauto.
      + intros c c' c'' (Cc & Cc' & Ha & Hb & Hn & Hs) (_ & Cc'' & Ha' & Hb' & Hn' & Hs');
          split; [exact Cc | split; [exact Cc'' | split; [eapply TA0; eassumption | split; [| split]]]].
        * assert (Hac : RA0 (cfst c) (cfst c'')) by (eapply TA0; eassumption).
          assert (Hcc : RA0 (cfst c) (cfst c)) by (eapply TA0; [exact Ha | apply SA0, Ha]).
          destruct (HB0 _ _ Hac) as [_ [SB TB]]; eapply TB.
          -- apply (FB0 _ _ _ _ Ha Hac Hcc), Hb.
          -- apply (FB0 _ _ _ _ Ha' Hac (SA0 _ _ Ha)), Hb'.
        * intros d xi sigma m A1 B1 rho1 delta1 e [-> | ->].
          -- apply Hn; left; reflexivity.
          -- apply Hn'; right; reflexivity.
        * intros d xi sigma a [-> | ->].
          -- apply Hs; left; reflexivity.
          -- apply Hs'; right; reflexivity. }
  - (* paths *)
    destruct (IHteq_1 Hr Hr') as [K0 [S0 T0]], (IHteq_2 Hr Hr') as [K1 [S1 T1]]; clear IHteq_1 IHteq_2.
    assert (HA : forall sigma r,
      teq_ l U A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta'))
        A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r) /\ per (RA sigma r))
      by (intros; apply H0; mono).
    clear H0; split.
    { apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1);
        [intros; apply HA | exact K0 | exact K1 | apply S0, H3 | apply S1, H4 |].
      intros c c'; rewrite (H5 c c'); split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1');
        (split; [exact Cc | split; [exact Cc' | split; [exact Hp |]]]).
      + split; [| split; [| split]]; (eapply T0 + eapply T1); eassumption.
      + split; [| split; [| split]]; (eapply T0 + eapply T1);
          (eassumption || (apply S0 + apply S1); assumption). }
    { apply (per_releq _ _ H5); split.
      + intros c c' (Cc & Cc' & Hp & P0 & P0' & P1 & P1').
        split; [exact Cc' | split; [exact Cc | split; [| tauto]]].
        intros sigma r; apply (HA sigma r), Hp.
      + intros c c' c'' (Cc & Cc' & Hp & P0 & P0' & P1 & P1') (_ & Cc'' & Hp' & _ & P0'' & _ & P1'').
        split; [exact Cc | split; [exact Cc'' | split; [| tauto]]].
        intros sigma r; eapply (HA sigma r); [apply Hp | apply Hp']. }
  - (* Glue types off their cofibration *)
    destruct (IHteq_ Hr Hr') as [KB0 [SB0 TB0]]; clear IHteq_.
    assert (H1' : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a)
                                  = decide [] (csubst (dcomp s (dcomp sigma delta')) a')).
    { intros sigma s; rewrite <- !(csubst_seq _ _ _ (dcomp_assoc s sigma _)); apply H1. }
    assert (HB : forall sigma,
      teq_ l U B' (cenv_shift sigma rho') (dcomp sigma delta') B (cenv_shift sigma rho) (dcomp sigma delta)
        (RB sigma) /\ per (RB sigma))
      by (intros; apply H4; mono).
    assert (HT : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      teq_ l U T' (cenv_shift sigma rho') (dcomp sigma delta') T (cenv_shift sigma rho) (dcomp sigma delta)
        (RT sigma) /\ per (RT sigma))
      by (intros; apply H6; [assumption | mono | mono]).
    assert (HT2 : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
      teq_ l U T' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta'))
        T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)) (RT2 sigma s) /\
      per (RT2 sigma s))
      by (intros; apply H8; [assumption | mono | mono]).
    clear H4 H6 H8.
    assert (ST : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall x y, RT s x y -> RT s y x)
      by (intros s Hs; apply (HT s Hs)).
    assert (TT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                 forall x y z, RT s x y -> RT s y z -> RT s x z)
      by (intros s Hs; apply (HT s Hs)).
    assert (ST2 : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
                  forall x y, RT2 sigma s x y -> RT2 sigma s y x)
      by (intros sigma s Hs; apply (HT2 sigma s Hs)).
    assert (SB : forall sigma x y, RB sigma x y -> RB sigma y x) by (intros sigma; apply (HB sigma)).
    (* The relation at [B] of both sides' ungluings, from either side's. *)
    assert (L : forall c c', creg c -> creg c' ->
      RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') ->
      (forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c')) ->
      RB0 (cunglue a' rho' delta' (ceval f' rho' delta') c) (cunglue a' rho' delta' (ceval f' rho' delta') c')).
    { intros c c' Cc Cc' Hb Ht.
      assert (Hcc : RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c))
        by (eapply TB0; [exact Hb | apply SB0, Hb]).
      assert (Htc : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                    RT s (comp_shift s c) (comp_shift s c))
        by (intros s Hs; eapply (TT s Hs); [apply Ht, Hs | apply (ST s Hs), Ht, Hs]).
      eapply TB0; [apply SB0, (H10 c c Cc Cc Hcc Htc) | apply (H10 c c' Cc Cc' Hb Ht)]. }
    assert (L' : forall c c', creg c -> creg c' ->
      RB0 (cunglue a' rho' delta' (ceval f' rho' delta') c) (cunglue a' rho' delta' (ceval f' rho' delta') c') ->
      (forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c')) ->
      RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c')).
    { intros c c' Cc Cc' Hb Ht.
      assert (Hcc : RB0 (cunglue a' rho' delta' (ceval f' rho' delta') c')
                      (cunglue a' rho' delta' (ceval f' rho' delta') c'))
        by (eapply TB0; [apply SB0, Hb | exact Hb]).
      assert (Htc : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                    RT s (comp_shift s c') (comp_shift s c'))
        by (intros s Hs; eapply (TT s Hs); [apply (ST s Hs), Ht, Hs | apply Ht, Hs]).
      eapply TB0; [apply (H11 c c' Cc Cc' Hb Ht) | apply SB0, (H11 c' c' Cc' Cc' Hcc Htc)]. }
    split.
    { apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE).
      + exact H0.
      + exact H.
      + intros sigma; symmetry; apply H1.
      + exact KB0.
      + intros sigma; apply HB.
      + intros sigma Hs; rewrite <- H1 in Hs; apply HT, Hs.
      + intros sigma s Hs; rewrite <- H1' in Hs; apply HT2, Hs.
      + intros sigma Hs x x' Hx; rewrite <- H1 in Hs.
        apply SB, H9; [exact Hs | apply ST; [exact Hs | exact Hx]].
      + intros c c' Cc Cc' Hb Ht; apply SB0, H11; [exact Cc' | exact Cc | apply SB0, Hb |].
        intros s Hs; apply ST; [exact Hs | apply Ht; rewrite <- H1; exact Hs].
      + intros c c' Cc Cc' Hb Ht; apply SB0, H10; [exact Cc' | exact Cc | apply SB0, Hb |].
        intros s Hs; apply ST; [exact Hs | apply Ht; rewrite <- H1; exact Hs].
      + intros sigma c c' Hs Cc Cc' Hb Ht; rewrite <- H1 in Hs.
        apply SB, H13; [exact Hs | exact Cc' | exact Cc | apply SB, Hb |].
        intros s Hs2; apply ST2; [exact Hs2 | apply Ht; rewrite <- H1'; exact Hs2].
      + intros sigma c c' Hs Cc Cc' Hb Ht; rewrite <- H1 in Hs.
        apply SB, H12; [exact Hs | exact Cc' | exact Cc | apply SB, Hb |].
        intros s Hs2; apply ST2; [exact Hs2 | apply Ht; rewrite <- H1'; exact Hs2].
      + intros c c'; rewrite (H14 c c').
        split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split]]).
        * apply L; assumption.
        * intros sigma Hs; apply Ht; rewrite H1; exact Hs.
        * apply L'; [exact Cc | exact Cc' | exact Hb |]. intros s Hs; apply Ht; rewrite <- H1; exact Hs.
        * intros sigma Hs; apply Ht; rewrite <- H1; exact Hs.
      + intros sigma Hs; rewrite <- H1 in Hs; apply H16; [exact Hs | mono | mono].
      + intros sigma Hs; rewrite <- H1 in Hs.
        assert (PE : per (RE sigma)) by (apply (H16 sigma Hs); mono).
        apply (proj1 PE), H17, Hs. }
    { apply (per_releq _ _ H14); split.
      + intros c c' (Cc & Cc' & Hb & Ht); split; [exact Cc' | split; [exact Cc | split; [apply SB0, Hb |]]].
        intros sigma Hs; apply (ST _ Hs), Ht, Hs.
      + intros c c' c'' (Cc & Cc' & Hb & Ht) (_ & Cc'' & Hb' & Ht');
          split; [exact Cc | split; [exact Cc'' | split; [eapply TB0; eassumption |]]].
        intros sigma Hs; eapply (TT _ Hs); [apply Ht, Hs | apply Ht', Hs]. }
  - (* Glue types on their cofibration *)
    destruct (IHteq_ Hr Hr') as [K P]; split; [| exact P].
    apply teq_glue_r_any; [exact K | exact Hr' | exact H].
  - destruct (IHteq_ Hr Hr') as [K P]; split; [| exact P].
    apply teq_glue_l; [exact H0 | exact K].
  - (* decodings *)
    pose proof (proj1 H) as (A1 & d1 & Hc).
    destruct (H1 _ _ Hc (cenv_mono_code _ _ (cmono_eval _ _ _ Hr)) Hr') as [K P]; split; [| exact P].
    apply (teq_el_r_any _ _ _ _ _ _ _ _ _ K Hr' _ _ _ Rn _ H); [| exact H2 | exact H4 | exact H6].
    intros B1 e1 Hc'; apply (H1 _ _ Hc'); [mono | exact Hr'].
  - pose proof (proj1 H0) as (A1 & d1 & Hc).
    destruct (H2 _ _ Hc Hr (cenv_mono_code _ _ (cmono_eval _ _ _ Hr'))) as [K P]; split; [| exact P].
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [exact H0 | | exact H3 | exact H5 | exact H7].
    intros B1 e1 Hc'; apply (H2 _ _ Hc'); [exact Hr | mono].
  - (* neutral codes *)
    assert (Eq : forall sigma,
      ((exists e, ccne (ceval t rho delta) sigma e) <-> (exists e, ccne (ceval t' rho' delta') sigma e)) /\
      ((exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
       (exists A1 d1, ccode (ceval t' rho' delta') sigma A1 d1))).
    { intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & _) | (A1 & d1 & A1' & d1' & Hc & Hc')].
      + split; [split; intros _; eexists; eassumption |].
        split; intros (A2 & d2 & Hc); [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc) |
                                       destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr') He' Hc)].
      + split; [| split; intros _; do 2 eexists; eassumption].
        split; intros (e & He); [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc) |
                                 destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr') He Hc')]. }
    assert (PS : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) -> per (Rs sigma)).
    { intros sigma (A1 & d1 & Hc).
      destruct (proj1 (proj2 (Eq sigma)) (ex_intro _ A1 (ex_intro _ d1 Hc))) as (A1' & d1' & Hc').
      apply (H2 _ _ _ _ _ Hc Hc'); mono. }
    split.
    { apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq' Rq); [| | | | exact H7 | exact H8 | exact H4 | exact H5 | exact H12 | exact H10 | assumption | assumption].
      + destruct H as (e & e' & He & He' & E); exists e', e.
        split; [exact He' | split; [exact He | symmetry; exact E]].
      + intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E) | (A1 & d1 & A1' & d1' & Hc & Hc')].
        * left; exists e', e; split; [exact He' | split; [exact He | symmetry; exact E]].
        * right; exists A1', d1', A1, d1; split; assumption.
      + intros sigma A1' d1' A1 d1 Hc' Hc; apply (H2 _ _ _ _ _ Hc Hc'); mono.
      + intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
          intros sigma; destruct (Hs sigma) as [Hn Hcd];
          split; intros X; first [apply Hn | apply Hcd]; apply (Eq sigma), X. }
    { apply (per_releq _ _ H3); split.
      + intros c c' (Cc & Cc' & Hs); split; [exact Cc' | split; [exact Cc |]].
        intros sigma; destruct (Hs sigma) as [Hn Hcd]; split.
        * intros X; destruct (Hn X) as (x & E & E'); exists x; split; assumption.
        * intros X; apply (PS _ X), Hcd, X.
      + intros c c' c'' (Cc & Cc' & Hs) (_ & Cc'' & Hs'); split; [exact Cc | split; [exact Cc'' |]].
        intros sigma; destruct (Hs sigma) as [Hn Hcd], (Hs' sigma) as [Hn' Hcd']; split.
        * intros X; destruct (Hn X) as (x & E & E'), (Hn' X) as (y & F & F').
          rewrite (cnf_unique _ _ _ _ E' F) in E; exists y; split; assumption.
        * intros X; eapply (PS _ X); [apply Hcd, X | apply Hcd', X]. }
Qed.

End Sym.

(** * Examples *)

(** A Glue type over [bool] on the true cofibration is equal to [bool],
    by symmetry from NbePerUnfold.v's example; at the level [0] no
    universe is related. *)
Example teq_glue_top_bool rho delta rho' delta' f B :
  cenv_mono rho -> cenv_mono rho' -> teq 0 (TGlue ctop TBool f B) rho' delta' TBool rho delta bool_rel.
Proof.
  intros Hr Hr'.
  exact (proj1 (teq_sym 0 (uels 0) (fun j Hj => ltac:(lia)) (fun j Hj => ltac:(lia)) _ _ _ _ _ _ _
    (teq_bool_glue_top 0 rho delta rho' delta' f B Hr) Hr Hr')).
Qed.
