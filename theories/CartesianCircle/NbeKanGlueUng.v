(** The [unglue]s of related elements of two Glue closures in C2's
    completeness model: at a stage where the two cofibrations agree,
    an element related to another at a Glue closure has its [unglue]
    related at [B] to the other's [unglue] along the other closure, by
    the closures' interchange clause where the cofibrations fail, and
    by the equivalences, related at [equiv T B], where they hold; and
    so the [unglue]s of two tubes related along two Glue lines are
    related along [B].

    Source: Written here, following C2's NbeKanGlueUng.v (CartesianGlue),
    unchanged; C2's file follows C2's NbeUnglueCross.v
    ([cung_cross_on]) and OpenWeakGlue.v ([ocomp_on_unglue]), for the
    definitions of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 ([icom], p. 449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanWeak, CartesianCircle.NbePerGlue,
    CartesianCircle.NbeSemUnglue, CartesianCircle.NbeNeUnglue,
    CartesianCircle.NbeSubst, CartesianCircle.NbeKanSigmaLaws,
    CartesianCircle.ComGlue, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeKanWeak.
From Loquat.CartesianCircle Require Import NbePerGlue NbeSemUnglue NbeNeUnglue NbeSubst
  NbeKanSigmaLaws ComGlue.
Import ListNotations.

(** * The [unglue]s at one stage *)

(** At a stage where the cofibrations agree, the [unglue] of an element
    related to another at a Glue closure is related at [B] to the
    other's [unglue] along the other closure. *)
Lemma cper_cung_rel a T f B a' T' f' B' E E' D u u' : cereg E -> cereg E' ->
  cteq (TGlue a T f B) E D (TGlue a' T' f' B') E' D ->
  decide [] (csubst D a) = decide [] (csubst D a') ->
  (decide [] (csubst D a) = true -> cper (equiv T B) E D (ceval f E D) (ceval f' E' D)) ->
  cper (TGlue a T f B) E D u u' ->
  cper B E D (cung a f E D u) (cung a' f' E' D u').
Proof.
  intros G G' HG Da HE P; destruct (cper_reg _ _ _ _ _ P) as (R & R').
  destruct (decide [] (csubst D a)) eqn:Ea.
  - (* where they hold, by the equivalences' functions *)
    pose proof (cper_sigma_fst _ _ _ _ _ _ _ _ G (creg_fst _ (creg_eval _ _ _ G))
      (creg_fst _ (creg_eval _ _ _ G')) (ccof_refl _) (ccof_refl _) (HE eq_refl)) as PF.
    pose proof (proj1 (cper_glue_on a T f B E D u u' Ea) P) as PT.
    pose proof (cper_fun_app _ _ _ _ _ _ _ _ G PF PT) as Q; unfold cung.
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) R)
      (ccof_sym _ _ (ccof_unglue_on _ _ _ _ _ Ea (creg_eval _ _ _ G) R)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G') R')
      (ccof_sym _ _ (ccof_unglue_on _ _ _ _ _ (eq_sym Da) (creg_eval _ _ _ G') R')) Q).
  - (* where they fail, by the closures' interchange clause *)
    destruct (proj1 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ Ea (eq_sym Da)) HG)
      as (_ & _ & _ & _ & _ & _ & (I1 & _) & _).
    destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ Ea) P) as (_ & _ & PU & PT).
    exact (I1 _ _ R R' PU PT).
Qed.

(** The same for evaluated [unglue]s. *)
Lemma cper_unglue_rel a T f B a' T' f' B' E E' D t t' : cereg E -> cereg E' ->
  cteq (TGlue a T f B) E D (TGlue a' T' f' B') E' D ->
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
  exact (cper_cung_rel _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HG Da HE P).
Qed.

(** * The [unglue]s of a tube *)

(** The [unglue]s of two tubes related along two Glue lines are
    related along [B], given the lines equal, their cofibrations
    agreeing, and the equivalences related where they hold, at every
    later stage and direction. *)
Lemma cper_unglue_tube a T f B a' T' f' B' c t t' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cteq (TGlue a T f B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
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
  exact (cper_unglue_rel _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (HG sigma x) (Da sigma x) (HE sigma x) (Ht sigma x Hc)).
Qed.
