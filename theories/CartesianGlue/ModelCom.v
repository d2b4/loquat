(** Kan composition in C2's model (Model.v), first part: what [com]
    asks of its line, tubes and base, closed under substitutions of
    dimensions, so that [com] of related data is related after every
    substitution; coercion and filling from it; and the cases of a
    tube whose cofibration holds, of [bool], and of Π types, each
    given [com_ok] at smaller lines.

    Source: Written here, following C1c's ModelCom.v (CartesianPiSigma),
    whose cases these restate over any dimensions, and through it
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §4,
    Theorem 4.19 (p. 23), that compositions are computable, through the
    reduction rule of composition in Π types (Angiuli et al., MSCS 31,
    2021, §2.9, p. 446, which C2's [com_pi] follows). Departures from
    C1c's: the line and the dimensions are any, not points, so the
    line, the base, the tubes and the cofibrations are asked related
    after every substitution of dimensions ([com_pre]), as the domain
    of a Π type asks of an argument (Model.v); [com_pre] is closed
    under substitution ([com_pre_dsubst]), so [com_ok] at every
    instance of a line relates [com] after every substitution
    ([com_ksty]), which the base of [fill], shifted past the line's
    variable, needs. The right line is taken without a face here; the
    Σ and path cases are in ModelComSigma.v and ModelComPath.v, and the
    Glue case, the faces on the right and the induction that ends in
    every line are left to a later part.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelKripke, CartesianGlue.ModelReducts,
    CartesianGlue.ContextLaws, CartesianGlue.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelKripke ModelReducts.
From Loquat.CartesianGlue Require Import ContextLaws Induction.
Import ListNotations.

(** * What [com] asks *)

(** The line [A] takes the composition's direction as dimension index
    0, as in Syntax.v. Two lines are equal, two cofibrations hold, the
    tubes are related where their cofibration holds, the bases are
    related, and the tube meets the base at [r], each after every
    substitution of dimensions. *)
Definition com_pre (A A' : ty) (a a' : cof) (t t' b b' : tm) (r : dim) : Prop :=
  kteq A A' /\
  (forall tau, sat dvar (csubst tau a) <-> sat dvar (csubst tau a')) /\
  (forall tau w, sat dvar (csubst tau a) ->
     sty (ty_dsubst (dscons w tau) A) (tm_dsubst (dscons w tau) t)
       (tm_dsubst (dscons w tau) t')) /\
  ksty (ty_dsubst1 r A) b b' /\
  (forall tau, sat dvar (csubst tau a) ->
     sty (ty_dsubst (dscons (dsubst tau r) tau) A)
       (tm_dsubst (dscons (dsubst tau r) tau) t) (tm_dsubst tau b)).

(** What [com] in the line [A] satisfies: from [r] to [r'], and from
    [r] to itself. *)
Definition com_goal (A A' : ty) (a a' : cof) (t t' b b' : tm) (r r' : dim) : Prop :=
  com_pre A A' a a' t t' b b' r ->
  sty (ty_dsubst1 r' A) (com A r r' a t b) (com A' r r' a' t' b') /\
  sty (ty_dsubst1 r A) (com A r r a t b) b.

Definition com_ok (A : ty) : Prop :=
  forall A' a a' t t' b b' r r', com_goal A A' a a' t t' b b' r r'.

Lemma whs1 t u : whstep t u -> whsteps t u.
Proof. intros H; eauto using whsteps. Qed.

(** * After every substitution *)

Lemma ty_dsubst_inst tau r A :
  ty_dsubst (dscons (dsubst tau r) tau) A = ty_dsubst tau (ty_dsubst1 r A).
Proof. unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity. Qed.

Lemma tm_dsubst_inst tau r t :
  tm_dsubst (dscons (dsubst tau r) tau) t = tm_dsubst tau (tm_dsubst1 r t).
Proof. unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [|n]; reflexivity. Qed.

Lemma com_pre_dsubst rho A A' a a' t t' b b' r :
  com_pre A A' a a' t t' b b' r ->
  com_pre (ty_dsubst (dup rho) A) (ty_dsubst (dup rho) A') (csubst rho a) (csubst rho a')
    (tm_dsubst (dup rho) t) (tm_dsubst (dup rho) t') (tm_dsubst rho b) (tm_dsubst rho b')
    (dsubst rho r).
Proof.
  intros (HL & Ea & Ht & Hb & Hab); split; [| split; [| split; [| split]]].
  - intros sigma; rewrite !ty_dsubst_comp; apply HL.
  - intros tau; rewrite !csubst_comp; apply Ea.
  - intros tau w H; rewrite csubst_comp in H.
    rewrite (ty_dsubst_dup_dscons rho tau w A), !tm_dsubst_comp.
    rewrite !(tm_dsubst_ext _ _ _ (dup_dscons rho tau w)); apply Ht, H.
  - rewrite <- ty_dsubst_dsubst1; apply ksty_dsubst, Hb.
  - intros tau H; rewrite csubst_comp in H; specialize (Hab _ H).
    rewrite dsubst_comp, ty_dsubst_dup_dscons, tm_dsubst_comp, tm_dsubst_comp.
    rewrite (tm_dsubst_ext _ _ _ (dup_dscons rho tau _)); exact Hab.
Qed.

(** [com_ok] at every instance of a line relates [com] after every
    substitution. *)
Lemma com_ksty A A' a a' t t' b b' r r' :
  (forall rho, com_ok (ty_dsubst (dup rho) A)) -> com_pre A A' a a' t t' b b' r ->
  ksty (ty_dsubst1 r' A) (com A r r' a t b) (com A' r r' a' t' b') /\
  ksty (ty_dsubst1 r A) (com A r r a t b) b.
Proof.
  intros IC H; split; intros rho; rewrite ty_dsubst_dsubst1; cbn [tm_dsubst];
    destruct (IC rho _ _ _ _ _ _ _ _ (dsubst rho r') (com_pre_dsubst rho _ _ _ _ _ _ _ _ _ H))
      as [H1 H2]; assumption.
Qed.

(** * Coercion and filling *)

Lemma coe_pre A A' u u' r :
  kteq A A' -> ksty (ty_dsubst1 r A) u u' -> com_pre A A' cbot cbot abort abort u u' r.
Proof.
  intros HL Hu; split; [exact HL | split; [reflexivity | split; [| split; [exact Hu |]]]];
    intros tau; [intros w |]; intros H; contradiction (sat_cbot H).
Qed.

Lemma coe_ksty A A' u u' r w :
  (forall rho, com_ok (ty_dsubst (dup rho) A)) -> kteq A A' -> ksty (ty_dsubst1 r A) u u' ->
  ksty (ty_dsubst1 w A) (coe A r w u) (coe A' r w u') /\
  ksty (ty_dsubst1 r A) (coe A r r u) u.
Proof. intros IC HL Hu; exact (com_ksty _ _ _ _ _ _ _ _ _ _ IC (coe_pre _ _ _ _ _ HL Hu)). Qed.

(** Filling by coercion, with the line's variable free. *)
Lemma fill_ksty A A' u u' r :
  (forall rho, com_ok (ty_dsubst (dup rho) A)) -> kteq A A' -> ksty (ty_dsubst1 r A) u u' ->
  ksty A (fill A r cbot abort u) (fill A' r cbot abort u').
Proof.
  intros IC HL Hu.
  assert (IC' : forall rho, com_ok (ty_dsubst (dup rho) (ty_dsubst (dup dshift) A))).
  { intros rho; rewrite ty_dsubst_comp.
    rewrite (ty_dsubst_ext _ _ (dup (fun n => rho (S n)))) by (intros [|n]; reflexivity).
    apply IC. }
  destruct (com_ksty _ _ _ _ _ _ _ _ _ (dvar 0) IC'
              (com_pre_dsubst dshift _ _ _ _ _ _ _ _ _ (coe_pre _ _ _ _ _ HL Hu))) as [H _].
  rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift in H; exact H.
Qed.

(** * The cases of a tube and of [bool] *)

Lemma com_ok_tube A A' a a' t t' b b' r r' :
  sat dvar a -> com_goal A A' a a' t t' b b' r r'.
Proof.
  intros Ha (HL & Ea & Ht & Hb & Hab).
  assert (Ha' : sat dvar a') by (rewrite <- (csubst_id a'), <- Ea, csubst_id; exact Ha).
  rewrite <- (csubst_id a) in Ha; split.
  - eapply sty_expand_l; [apply whs1, WH_com_tube; rewrite csubst_id in Ha; exact Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_tube, Ha' |].
    exact (Ht dvar r' Ha).
  - eapply sty_expand_l; [apply whs1, WH_com_tube; rewrite csubst_id in Ha; exact Ha |].
    specialize (Hab _ Ha); rewrite dsubst_id, tm_dsubst_id in Hab; exact Hab.
Qed.

Lemma com_ok_bool A' a a' t t' b b' r r' :
  face A' = None -> ~ sat dvar a -> com_goal TBool A' a a' t t' b b' r r'.
Proof.
  intros EA' Ha (HL & Ea & _ & Hb & _).
  assert (Ha' : ~ sat dvar a') by (rewrite <- (csubst_id a'), <- Ea, csubst_id; exact Ha).
  assert (H0 := kteq_teq _ _ HL); destruct A'; no_mixed H0.
  apply ksty_sty in Hb; split.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_bool, Ha' |]; exact Hb.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    exact (sty_refl_l _ _ _ (teq_per _ _ teq_bool) Hb).
Qed.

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

(** * Examples *)

(** Coercion of [true] along [bool], from 0 to 1, is related to
    itself. *)
Example sem_coe_true : sty TBool (coe TBool d0 d1 ttrue) (coe TBool d0 d1 ttrue).
Proof.
  exact (proj1 (com_ok_bool TBool cbot cbot abort abort ttrue ttrue d0 d1 eq_refl sat_cbot
                  (coe_pre _ _ _ _ _ kteq_bool ksty_true))).
Qed.
