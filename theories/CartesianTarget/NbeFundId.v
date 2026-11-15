(** The cases of C5's fundamental lemma at the terms of identity types
    whose types the motive relates by validity ([ckv]): the motive
    (NbeFundMotive.v) of the typings of [idpair] and of [idJ], of
    [idpair]'s congruence and of [idJ]'s computation rule at a pair
    ([E_idJ_pair]), from the motives of the premises, with [idJ]'s
    congruence between valid pairs of types and motives ([cv_idJ]). An
    identity type well-formed in the model has its ends of its type
    ([csem_id_end], through its path type's ends), which [idJ]'s rules
    ask. The semantic rules are NbeSemId.v's, NbeSemIdJ.v's and
    NbeSemIdJPair.v's, at each substitution of dimensions, with the
    Kan clauses of [com_u]'s codes by NbeKanUGlueOff.v's
    [cuhyps_kan_all]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundamental.v
    (CartesianUniverses) at its cases for path types, and C5's
    NbeSemS1indRhs.v ([cv_s1ind]) for a semantic rule whose premises
    hold at every substitution of dimensions. The rules are those of
    Typing.v, read in the completeness model (NbeSemJudg.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundSumId.
From Loquat.CartesianTarget Require Import NbeSemId NbeSemIdJ NbeSemIdJPair NbeSemPath NbePathEnds NbeIdPart
  NbeSemS1indRhs NbeKanUGlueOff DimStability.
Import ListNotations.

(** * The ends of an identity type *)

(** An identity type well-formed in the model has each end of its
    type: its path type relates the ends. *)
Lemma csem_id_end b phi Gamma A a0 a1 : csem_wf_ty phi Gamma A -> csem_wf_ty phi Gamma (TId A a0 a1) ->
  csem_has_ty phi Gamma (tend b a0 a1) A.
Proof.
  intros HA (_ & l & HI); split; [exact HA |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HI _ _ _ _ _ Hs G G' E) as T; cbn [ty_subst] in T.
  pose proof (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ G G' (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ G G' T)) as P.
  apply (proj1 (cper_dshift _ _ _ _ _ _ G)) in P.
  destruct b; exact P.
Qed.

Lemma cv_ty_id_ends phi Gamma A a0 a1 : cv_ty phi Gamma (TId A a0 a1) ->
  cv_has phi Gamma a0 A /\ cv_has phi Gamma a1 A.
Proof.
  intros (K & _); pose proof (ckv_csv _ _ _ _ K) as HI; pose proof (ckv_csv _ _ _ _ (proj2 K)) as HA.
  split; intros zeta; [exact (csem_id_end false _ _ _ _ _ (HA zeta) (HI zeta)) |
    exact (csem_id_end true _ _ _ _ _ (HA zeta) (HI zeta))].
Qed.

(** * Pairs into the singleton *)

Lemma cv_pair_singleton phi Gamma A a0 a1 u u' : ckv phi Gamma A A -> cv_has phi Gamma a0 A ->
  cv_has phi Gamma a1 A -> cv_eq phi Gamma u u' (TId A a0 a1) ->
  cv_eq phi Gamma (pair a0 u) (pair a0 u') (singleton A a1).
Proof.
  intros KA H0 H1 Hu zeta; rewrite ty_dsubst_singleton.
  exact (csem_pair_singleton _ _ _ _ _ _ _ (ckv_csv _ _ _ _ KA zeta) (H0 zeta) (H1 zeta) (Hu zeta)).
Qed.

(** * The eliminator *)

(** [idJ]'s congruence at every substitution of dimensions, between
    valid pairs of types and of motives. *)
Lemma cv_idJ phi Gamma A A' a0 a1 C C' c c' u u' : ckv phi Gamma A A' ->
  cv_has phi Gamma a0 A -> cv_has phi Gamma a1 A -> ckv phi (singleton A a1 :: Gamma) C C' ->
  cv_eq phi Gamma c c' (ty_subst1 (pair a1 (trefl a1)) C) -> cv_eq phi Gamma u u' (TId A a0 a1) ->
  cv_eq phi Gamma (idJ A C c u) (idJ A' C' c' u') (ty_subst1 (pair a0 u) C).
Proof.
  intros KA H0 H1 KC Hc Hu zeta.
  pose proof (ckv_dsubst _ zeta _ _ _ KA) as KA'; pose proof (ckv_dsubst _ zeta _ _ _ KC) as KC'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ H0) as H0'; pose proof (cv_eq_dsubst zeta _ _ _ _ _ H1) as H1'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ Hc) as Hc'; specialize (Hu zeta).
  cbn [map] in KC'; rewrite ty_dsubst_singleton in KC'.
  rewrite ty_dsubst_subst1 in Hc'; cbn [tm_dsubst] in Hc'; rewrite tm_dsubst_trefl in Hc'.
  rewrite ty_dsubst_subst1; cbn [tm_dsubst ty_dsubst] in Hu |- *.
  exact (csem_idJ _ _ _ _ _ _ _ _ _ _ _ _ cuhyps_kan_all KA' H0' H1' KC' Hc' Hu).
Qed.

Lemma cfund_idJ phi Gamma A a0 a1 C c p : cv_typing phi Gamma p (TId A a0 a1) -> cv_ty phi Gamma A ->
  cv_ty phi (singleton A a1 :: Gamma) C -> cv_typing phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  cv_typing phi Gamma (idJ A C c p) (ty_subst1 (pair a0 p) C).
Proof.
  intros Hp KA KC Hc; destruct (cv_ty_id_ends _ _ _ _ _ (cv_typing_ty Hp)) as (H0 & H1).
  ctyping; [exact (cv_idJ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 KA) H0 H1 (proj1 KC) (proj1 Hc) (proj1 Hp)) |].
  exact (cv_ty_subst1 _ _ _ _ _ (cv_pair_singleton _ _ _ _ _ _ _ (proj1 KA) H0 H1 (proj1 Hp)) KC).
Qed.

(** [idJ] at a pair equals [idJ_pair]. *)
Lemma cfund_idJ_pair phi Gamma A a0 a1 C c a p : cv_ty phi Gamma (TId A a0 a1) ->
  cv_typing phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  cv_tmeq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) -> cv_ty phi Gamma A ->
  cv_ty phi (singleton A a1 :: Gamma) C -> cv_typing phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  cv_tmeq phi Gamma (idJ A C c (idpair a p)) (idJ_pair A C c a p) (ty_subst1 (pair a0 (idpair a p)) C).
Proof.
  intros KI Hp Hk KA KC Hc; destruct (cv_ty_id_ends _ _ _ _ _ KI) as (H0 & H1).
  assert (Hi : cv_has phi Gamma (idpair a p) (TId A a0 a1)).
  { intros zeta; pose proof (ckv_csv _ _ _ _ (proj1 KI) zeta) as HI.
    pose proof (proj1 Hp zeta) as P; pose proof (proj1 Hk zeta) as Q; cbn [map] in Q; dnorm.
    exact (csem_idpair _ _ _ _ _ _ _ _ _ HI (cof_eq_refl _ _) P Q). }
  split; [| exact (cv_ty_subst1 _ _ _ _ _ (cv_pair_singleton _ _ _ _ _ _ _ (proj1 KA) H0 H1 Hi) KC)].
  intros zeta.
  pose proof (ckv_dsubst _ zeta _ _ _ (proj1 KA)) as KA'; pose proof (ckv_dsubst _ zeta _ _ _ (proj1 KC)) as KC'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ H0) as H0'; pose proof (cv_eq_dsubst zeta _ _ _ _ _ H1) as H1'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ (proj1 Hc)) as Hc'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ (proj1 Hp)) as Hp'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ (proj1 Hk)) as Hk'.
  clear KI Hp Hk KA KC Hc H0 H1 Hi; dnorm.
  exact (csem_idJ_pair _ _ _ _ _ _ _ _ _ cuhyps_kan_all KA' H0' H1' Hp' Hk' KC' Hc').
Qed.

(** * Pairs *)

Lemma cfund_idpair phi Gamma A a0 a1 a p : cv_ty phi Gamma (TId A a0 a1) ->
  cv_typing phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  cv_tmeq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
  cv_typing phi Gamma (idpair a p) (TId A a0 a1).
Proof.
  intros KI Hp Hk; ctyping; [| exact KI].
  intros zeta; pose proof (ckv_csv _ _ _ _ (proj1 KI) zeta) as HI.
  pose proof (proj1 Hp zeta) as P; pose proof (proj1 Hk zeta) as Q; cbn [map] in Q; dnorm.
  exact (csem_idpair _ _ _ _ _ _ _ _ _ HI (cof_eq_refl _ _) P Q).
Qed.

Lemma cfund_idpair_cong phi Gamma A a0 a1 a a' p p' : cv_typing phi Gamma (idpair a p) (TId A a0 a1) ->
  cof_eq phi a a' -> cv_tmeq phi Gamma p p' (TPath (ty_dshift A) a0 a1) ->
  cv_tmeq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
  cv_tmeq phi Gamma (idpair a p) (idpair a' p') (TId A a0 a1).
Proof.
  intros H Ha Hp Hk; pose proof (cv_typing_ty H) as KI; split; [| exact KI].
  intros zeta; pose proof (ckv_csv _ _ _ _ (proj1 KI) zeta) as HI.
  pose proof (proj1 Hp zeta) as P; pose proof (proj1 Hk zeta) as Q; cbn [map] in Q.
  pose proof (cof_eq_subst _ _ _ zeta Ha) as Ha'; dnorm.
  exact (csem_idpair _ _ _ _ _ _ _ _ _ HI Ha' P Q).
Qed.

(** * Examples *)

(** The ends of the identity type of [true] with itself are booleans,
    at the empty context. *)
Example csem_id_true_end : csem_has_ty nil nil ttrue TBool.
Proof. exact (csem_id_end false _ _ _ _ _ (csem_bool _ _ (csem_ctx_nil _)) csem_id_true). Qed.
