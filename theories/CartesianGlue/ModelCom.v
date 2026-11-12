(** Kan composition in C2's model (Model.v), first part: what [com]
    asks of its line, tubes and base, closed under substitutions of
    dimensions, so that [com] of related data is related after every
    substitution; coercion and filling from it; and the cases of a
    tube whose cofibration holds and of [bool].

    Source: Written here, following C1c's ModelCom.v (CartesianPiSigma),
    whose cases these restate over any dimensions, and through it
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §4,
    Theorem 4.19 (p. 23), that compositions are computable. Departures
    from C1c's: the line and the dimensions are any, not points, so the
    line, the base, the tubes and the cofibrations are asked related
    after every substitution of dimensions ([com_pre]), as the domain
    of a Π type asks of an argument (Model.v); [com_pre] is closed
    under substitution ([com_pre_dsubst]), so [com_ok] at every
    instance of a line relates [com] after every substitution
    ([com_ksty]), which the base of [fill], shifted past the line's
    variable, needs. The right line is taken without a face here; the
    Π, Σ and path cases are in ModelComPi.v, ModelComSigma.v and
    ModelComPath.v. The Glue case, the faces on the right and the
    induction that ends in every line are not proved: C2's consistency
    came by another route, and these files are kept as a start on
    canonicity (docs/process/decisions.md, 2026-10-23). Departure from
    the paper: [com_goal] also relates [com] from [r] to [r] to its
    base, which the paper, composing from 0 to 1, has no counterpart
    of; and it relates the compositions of related data, as Theorem
    4.19 (2) and (3) do, but not a composition to its reduct, as (1)
    does.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelKripke ModelReducts.
From Loquat.CartesianGlue Require Import ContextLaws.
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

(** * Examples *)

(** Coercion of [true] along [bool], from 0 to 1, is related to
    itself. *)
Example sem_coe_true : sty TBool (coe TBool d0 d1 ttrue) (coe TBool d0 d1 ttrue).
Proof.
  exact (proj1 (com_ok_bool TBool cbot cbot abort abort ttrue ttrue d0 d1 eq_refl sat_cbot
                  (coe_pre _ _ _ _ _ kteq_bool ksty_true))).
Qed.
