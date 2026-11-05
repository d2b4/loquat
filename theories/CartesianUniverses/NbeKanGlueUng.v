(** The [unglue]s of related elements of two Glue types in C4's
    completeness model (C4's Norm, part (n3d8g5d1),
    docs/plans/c4-norm.md): at a stage where the two cofibrations
    agree, an element related to another at a Glue type has its
    [unglue] related at [B] to the other's [unglue] along the other
    type, by the interchange clause of the derivation that relates the
    types where the cofibrations fail, and by the equivalences, related
    at [equiv T B], where they hold; and so the [unglue]s of two tubes
    related along two Glue lines are related along [B].

    Source: Written here, following C3's NbeKanGlueUng.v
    (CartesianCircle), with C4's relations: the interchange clause is
    read by inverting NbePer.v's [teq_glue], the derivation that
    relates the two Glue types, where C3 reads its clause of [cteq]
    ([cteq_glue_off]), and the relations at [B] and [T] by
    NbeCtx.v's [cper_iff]; the lines are equal at a level. C3's file
    follows C2's NbeKanGlueUng.v (CartesianGlue), C2's
    NbeUnglueCross.v ([cung_cross_on]) and OpenWeakGlue.v
    ([ocomp_on_unglue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanWeak,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NbeNeUnglue,
    CartesianUniverses.NbeGlueEval, CartesianUniverses.Equivalences,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanWeak.
From Loquat.CartesianUniverses Require Import NbeUnglueCross NbeNeUnglue NbeGlueEval Equivalences.
Import ListNotations.

(** * The [unglue]s at one stage *)

(** At a stage where the cofibrations agree, the [unglue] of an element
    related to another at a Glue type is related at [B] to the other's
    [unglue] along the other type. *)
Lemma cper_cung_rel l a T f B a' T' f' B' E E' D u u' : cereg E -> cereg E' ->
  cteq l (TGlue a T f B) E D (TGlue a' T' f' B') E' D ->
  decide [] (csubst D a) = decide [] (csubst D a') ->
  (decide [] (csubst D a) = true -> cper (equiv T B) E D (ceval f E D) (ceval f' E' D)) ->
  cper (TGlue a T f B) E D u u' ->
  cper B E D (cunglue a E D (ceval f E D) u) (cunglue a' E' D (ceval f' E' D) u').
Proof.
  intros G G' HG Da HE P; destruct (cper_reg _ _ _ _ _ P) as (Ru & Ru').
  destruct (decide [] (csubst D a)) eqn:Ea.
  - (* where they hold, by the equivalences' functions *)
    pose proof (cper_equiv_app _ _ _ _ _ _ _ _ G (HE eq_refl)
      (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Ea) P)) as Q.
    refine (cper_ccof _ _ _ _ _ _ _ G _ _ _ _ Q);
      first [apply ccof_sym, ccof_unglue_on; first [assumption | symmetry; assumption |
               apply creg_eval; assumption]
            | apply creg_unglue; first [assumption | apply creg_eval; assumption]].
  - (* where they fail, by the interchange clause of the derivation *)
    pose proof P as (l0 & R0 & D0 & _).
    destruct (proj1 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ G Ea D0) P) as (_ & _ & PB & PT).
    destruct HG as (R & DR).
    inversion DR as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? RB0 RB RT RT2 ? ? _ _ _ HB0 _ HT _ _ I1 _ _ _ _ _ _
                   | | | | | ]; subst; try congruence.
    assert (IB : forall x y, cper B E D x y <-> RB0 x y)
      by (intros x y; apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G' HB0)).
    apply IB, I1; [exact Ru | exact Ru' | apply IB, PB |].
    intros s Es; apply (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (HT s Es))), PT, Es.
Qed.

(** The same for evaluated [unglue]s. *)
Lemma cper_unglue_rel l a T f B a' T' f' B' E E' D t t' : cereg E -> cereg E' ->
  cteq l (TGlue a T f B) E D (TGlue a' T' f' B') E' D ->
  decide [] (csubst D a) = decide [] (csubst D a') ->
  (decide [] (csubst D a) = true -> cper (equiv T B) E D (ceval f E D) (ceval f' E' D)) ->
  cper (TGlue a T f B) E D (ceval t E D) (ceval t' E' D) ->
  cper B E D (ceval (unglue a f t) E D) (ceval (unglue a' f' t') E' D).
Proof.
  intros G G' HG Da HE P.
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G))
    _).
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G'))
    _).
  exact (cper_cung_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HG Da HE P).
Qed.

(** * The [unglue]s of a tube *)

(** The [unglue]s of two tubes related along two Glue lines are
    related along [B], given the lines equal, their cofibrations
    agreeing, and the equivalences related where they hold, at every
    later stage and direction. *)
Lemma cper_unglue_tube l a T f B a' T' f' B' c t t' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cteq l (TGlue a T f B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TGlue a' T' f' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a)
     = decide [] (csubst (dscons x (dcomp sigma delta)) a')) ->
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     cper (equiv T B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ceval f (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
       (ceval f' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) c ->
     cper (TGlue a T f B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  forall sigma x, Semantics.sat (dcomp sigma delta) c ->
  cper B (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (unglue a f t) rho delta sigma x) (ctube (unglue a' f' t') rho' delta sigma x).
Proof.
  intros G G' HG Da HE Ht sigma x Hc; unfold ctube.
  exact (cper_unglue_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (HG sigma x) (Da sigma x) (HE sigma x) (Ht sigma x Hc)).
Qed.
