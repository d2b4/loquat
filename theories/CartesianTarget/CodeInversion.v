(** Inversion of the typing of C5's codes of type formers: a code typed
    at any type has its parts typed as its typing rule asks, in some
    universe [U l0]. Typed at [U l], the code has its parts in a
    universe equal to [U l], not in [U l] itself: two universes may be
    equal under hypotheses whose faces are all absurd, so only a model
    would invert the level, and the rules that need the level take the
    parts' typing as premises instead (Typing.v).

    Source: Written here, following C3's [TypingInversion.v]
    (CartesianCircle), whose inversions of [com], [if] and [tsplit]
    take the same form, for the codes of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12 (pp. 449–450), with D3's codes
    (MLTTUniverses' [DeclarativeTyping.v]).

    C4's [CodeInversion.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Typing.
Import ListNotations.

(** * Codes of type formers *)

Lemma cpi_inv phi Gamma a b X :
  has_ty phi Gamma (cpi a b) X ->
  exists l, has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l).
Proof. intros H; remember (cpi a b) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

Lemma csigma_inv phi Gamma a b X :
  has_ty phi Gamma (csigma a b) X ->
  exists l, has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l).
Proof. intros H; remember (csigma a b) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

Lemma cpath_inv phi Gamma a a0 a1 X :
  has_ty phi Gamma (cpath a a0 a1) X ->
  exists l, has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) /\
    has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) /\ has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)).
Proof. intros H; remember (cpath a a0 a1) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

Lemma cglue_inv phi Gamma c t f b X :
  has_ty phi Gamma (cglue c t f b) X ->
  exists l, has_ty phi Gamma b (TU l) /\ has_ty (c :: phi) Gamma t (TU l) /\
    has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)).
Proof. intros H; remember (cglue c t f b) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

Lemma csum_inv phi Gamma a b X :
  has_ty phi Gamma (csum a b) X ->
  exists l, has_ty phi Gamma a (TU l) /\ has_ty phi Gamma b (TU l).
Proof. intros H; remember (csum a b) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

Lemma cid_inv phi Gamma a a0 a1 X :
  has_ty phi Gamma (cid a a0 a1) X ->
  exists l, has_ty phi Gamma a (TU l) /\ has_ty phi Gamma a0 (TEl a) /\ has_ty phi Gamma a1 (TEl a).
Proof. intros H; remember (cid a a0 a1) as w eqn:E; induction H; inversion E; subst; eauto. Qed.

(** * Examples *)

(** The code of [bool → bool] in [U 0] has its domain in a universe. *)
Example cpi_bool_inv :
  exists l, has_ty [] [] (cbool 0) (TU l).
Proof.
  destruct (cpi_inv [] [] (cbool 0) (cbool 0) (TU 0)) as (l & Ha & _);
    [| now exists l].
  apply T_cpi; [apply T_cbool, C_nil |].
  apply T_cbool, C_cons; [apply C_nil | apply (W_El _ _ 0), T_cbool, C_nil].
Qed.
