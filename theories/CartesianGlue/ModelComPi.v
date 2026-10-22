(** Kan composition in C2's model (Model.v), second part: the case of
    Π types, given [com_ok] at smaller lines, with the right line
    without a face.

    Source: Written here, following C1c's ModelComPi.v
    (CartesianPiSigma), whose [com_ok_pi] this restates over any
    dimensions, and through it Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), through the
    reduction rule of composition in Π types (Angiuli et al., MSCS 31,
    2021, §2.9, p. 446, which C2's [com_pi] follows). Departures from
    C1c's: an argument is related after every substitution of
    dimensions, as the domain of a Π type asks (Model.v), so its
    coercion and filling along the domain are related by [coe_ksty]
    and [fill_ksty], and the codomain of the reduct is read at an
    instance ([inst_fill_family]).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelCom, CartesianGlue.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelCom.
From Loquat.CartesianGlue Require Import Induction.
Import ListNotations.

(** * Π types *)

(** The codomain of the reduct of [com] in a Π type, at an instance. *)
Lemma inst_fill_family s A r u B :
  ty_dsubst1 s (ty_subst1 (fill A r cbot abort u) B)
  = ty_subst1 (coe A r s u) (ty_dsubst1 s B).
Proof. unfold ty_dsubst1 at 1; rewrite ty_dsubst_subst1; f_equal; apply fill_dsubst1. Qed.

Lemma com_ok_pi A B A' a a' t t' b b' r r' :
  (forall C, ty_msize C < ty_msize (TPi A B) -> com_ok C) ->
  face A' = None -> ~ sat dvar a -> com_goal (TPi A B) A' a a' t t' b b' r r'.
Proof.
  intros IH EA' Ha (HL & Ea & Ht & Hb & Hab).
  assert (Ha' : ~ sat dvar a') by (rewrite <- (csubst_id a'), <- Ea, csubst_id; exact Ha).
  assert (H0 := kteq_teq _ _ HL); destruct A' as [| A' B' | | |]; no_mixed H0; clear H0.
  assert (HAB : forall sigma, kteq (ty_dsubst sigma A) (ty_dsubst sigma A') /\
    forall u u', ksty (ty_dsubst sigma A) u u' ->
      teq (ty_subst1 u (ty_dsubst sigma B)) (ty_subst1 u' (ty_dsubst sigma B')))
    by (intros sigma; apply teq_pi, (HL sigma)).
  assert (PA := fun sigma => kteq_per _ _ (proj1 (HAB sigma))).
  assert (HBB : forall sigma u u', ksty (ty_dsubst sigma A) u u' ->
      teq (ty_subst1 u (ty_dsubst sigma B)) (ty_subst1 u' (ty_dsubst sigma B))).
  { intros sigma; apply (family_eq _ _ (ty_dsubst sigma B'));
      [intros u u'; apply (ksty_refl_r _ _ _ (PA sigma)) | intros; apply core_all | apply HAB]. }
  assert (LA : kteq A A') by (intros sigma; exact (kteq_teq _ _ (proj1 (HAB sigma)))).
  assert (LAA := kteq_refl_l _ _ LA).
  assert (IA : forall rho, com_ok (ty_dsubst (dup rho) A)) by (intros rho; apply IH; size_le).
  assert (IB : forall G, com_ok (ty_subst1 G B)) by (intros G; apply IH; size_le).
  (* The Π type at [r], after every substitution. *)
  assert (PB : forall rho, sty_per (ty_dsubst rho (ty_dsubst1 r (TPi A B))))
    by (intros rho; exact (teq_per _ _ (kteq_dsubst (dscons r dvar) _ _ HL rho))).
  (* The premises of [com] in the codomain, for a line [X] equal to [A]. *)
  assert (PRE : forall X Y a1 t1 b1 s u u', kteq A X -> ksty (ty_dsubst1 s A) u u' ->
    (forall tau, sat dvar (csubst tau a) <-> sat dvar (csubst tau a1)) ->
    (forall tau w, sat dvar (csubst tau a) ->
       sty (ty_dsubst (dscons w tau) (TPi A B)) (tm_dsubst (dscons w tau) t) (tm_dsubst (dscons w tau) t1)) ->
    ksty (ty_dsubst1 r (TPi A B)) b b1 ->
    (forall sigma, kteq (ty_dsubst sigma A) (ty_dsubst sigma X) ->
       forall x x', ksty (ty_dsubst sigma A) x x' ->
         teq (ty_subst1 x (ty_dsubst sigma B)) (ty_subst1 x' (ty_dsubst sigma Y))) ->
    (forall sigma, kteq (ty_dsubst sigma A) (ty_dsubst sigma X)) ->
    com_pre (ty_subst1 (fill A s cbot abort u) B) (ty_subst1 (fill X s cbot abort u') Y)
      a a1 (app t (fill A s cbot abort u)) (app t1 (fill X s cbot abort u'))
      (app b (coe A s r u)) (app b1 (coe X s r u')) r).
  { intros X Y a1 t1 b1 s u u' LX Hu Ea1 Ht1 Hb1 HXY LXs.
    assert (HF := fill_ksty _ _ _ _ _ IA LX Hu).
    destruct (coe_ksty _ _ _ _ _ r IA LX Hu) as [Hc _].
    split; [| split; [exact Ea1 | split; [| split]]].
    - intros sigma; rewrite !ty_dsubst_subst1; apply HXY; [apply LXs | apply ksty_dsubst, HF].
    - intros tau w H; specialize (Ht1 tau w H); rewrite ty_dsubst_subst1; cbn [tm_dsubst].
      cbn [ty_dsubst] in Ht1; rewrite sty_pi in Ht1; apply Ht1, ksty_dsubst, HF.
    - rewrite inst_fill_family; intros rho; rewrite ty_dsubst_subst1; cbn [tm_dsubst].
      specialize (Hb1 rho); unfold ty_dsubst1 in Hb1 |- *; cbn [ty_dsubst] in Hb1.
      rewrite sty_pi in Hb1; apply Hb1, ksty_dsubst, Hc.
    - intros tau H; specialize (Hab tau H); rewrite ty_dsubst_subst1; cbn [tm_dsubst].
      cbn [ty_dsubst] in Hab; rewrite sty_pi in Hab.
      rewrite (tm_dsubst_inst tau r (fill A s cbot abort u)), fill_dsubst1.
      apply Hab; rewrite ty_dsubst_inst; apply ksty_dsubst.
      exact (ksty_refl_l _ _ _ (kteq_per _ _ (kteq_dsubst (dscons r dvar) _ _ LA)) Hc). }
  rewrite <- (csubst_id a) in Ha; split.
  - eapply sty_expand_l; [apply whs1, WH_com_pi; rewrite csubst_id in Ha; exact Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_pi, Ha' |].
    rewrite ty_dsubst1_pi; apply sty_pi; intros u u' Hu.
    eapply sty_expand_l; [apply whs1, whstep_com_pi |].
    eapply sty_expand_r; [apply whs1, whstep_com_pi |].
    destruct (coe_ksty _ _ _ _ _ r' IA LA Hu) as [_ Hc'].
    destruct (IB (fill A r' cbot abort u) (ty_subst1 (fill A' r' cbot abort u') B') a a' _ _ _ _ r r'
                (PRE A' B' a' t' b' r' u u' LA Hu Ea Ht Hb (fun sigma _ => proj2 (HAB sigma))
                   (fun sigma => proj1 (HAB sigma)))) as [Hm _].
    rewrite inst_fill_family in Hm.
    apply (teq_sty _ _ _ _ (HBB (dscons r' dvar) _ _ Hc')), Hm.
  - eapply sty_expand_l; [apply whs1, WH_com_pi; rewrite csubst_id in Ha; exact Ha |].
    rewrite ty_dsubst1_pi; apply sty_pi; intros u u' Hu.
    eapply sty_expand_l; [apply whs1, whstep_com_pi |].
    assert (PAr := kteq_per _ _ (kteq_dsubst (dscons r dvar) _ _ LA)).
    assert (Hu0 := ksty_refl_l _ _ _ PAr Hu).
    destruct (coe_ksty _ _ _ _ _ r IA LAA Hu0) as [_ Hcc].
    assert (Htt : forall tau w, sat dvar (csubst tau a) ->
      sty (ty_dsubst (dscons w tau) (TPi A B)) (tm_dsubst (dscons w tau) t) (tm_dsubst (dscons w tau) t))
      by (intros tau w H; exact (sty_refl_l _ _ _ (teq_per _ _ (HL (dscons w tau))) (Ht tau w H))).
    assert (Hbb := ksty_refl_l _ _ _ (kteq_per _ _ (kteq_dsubst (dscons r dvar) _ _ HL)) Hb).
    destruct (IB (fill A r cbot abort u) (ty_subst1 (fill A r cbot abort u) B) a a _ _ _ _ r r
                (PRE A B a t b r u u LAA Hu0 (fun _ => iff_refl _) Htt Hbb (fun sigma _ => HBB sigma)
                   (fun sigma => kteq_refl_l _ _ (proj1 (HAB sigma))))) as [_ Hr].
    rewrite inst_fill_family in Hr.
    assert (Hy : sty (ty_subst1 (coe A r r u) (ty_dsubst1 r B)) (app b (coe A r r u)) (app b u')).
    { apply ksty_sty in Hbb; unfold ty_dsubst1 in Hbb |- *; cbn [ty_dsubst] in Hbb.
      rewrite sty_pi in Hbb; apply Hbb, (ksty_trans _ _ _ _ _ (kteq_dsubst (dscons r dvar) _ _ LA) Hcc Hu). }
    apply (teq_sty _ _ _ _ (HBB (dscons r dvar) _ _ Hcc)).
    exact (sty_trans _ _ _ _ _ (HBB (dscons r dvar) _ _ (ksty_refl_l _ _ _ PAr Hcc)) Hr Hy).
Qed.
