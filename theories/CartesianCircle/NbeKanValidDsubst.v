(** Validity at every substitution of dimensions ([ckv],
    NbeKanValid.v) closed under substitutions of dimensions, for the Kan
    predicate at every valid line, whose cases at path types, Π and Σ ask
    it at a line whose dimensions are substituted. Unlike C1c's, C3's
    [ckv], as C2's, reads its right side by its head under [φ], and a
    substitution can make [φ] entail a cofibration it did not: the right
    side's head after a substitution is the head of the substituted head,
    and a pair of Glue types off their cofibration becomes, where the
    substitution puts it on, a pair valid as its [T], by monotonicity in
    [φ] ([ckv_le]).

Source: Written here, following C2's NbeKanValidDsubst.v
    (CartesianGlue), with the circle's case; C2's file follows C1c's
    NbeKanLineAll.v (CartesianPiSigma), whose [ckv_dsubst] C2's extends
    with the clauses of [ckv] at Glue types, for the Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 (p. 448), read
    in the completeness model of NbePer.v at judgment level
    (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanValid, CartesianCircle.ComGlueLaws,
    CartesianCircle.ContextLaws, CartesianCircle.SyntaxLaws,
    CartesianInterval.Decision, CartesianInterval.Stability,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianInterval Require Syntax.
From Loquat.CartesianCircle Require Export NbeKanValid.
From Loquat.CartesianCircle Require Import ComGlueLaws ContextLaws SyntaxLaws.
Import ListNotations.

(** * The head after a substitution *)

(** The head of a substituted type is that of its substituted head. *)
Lemma ty_head_at_dsubst zeta phi A :
  ty_head_at (map (csubst zeta) phi) (ty_dsubst zeta A)
  = ty_head_at (map (csubst zeta) phi) (ty_dsubst zeta (ty_head_at phi A)).
Proof.
  induction A as [| | | | a T IHT f B _ |]; cbn [ty_head_at]; try reflexivity.
  destruct (decide phi a) eqn:Ha; [| reflexivity].
  rewrite <- IHT; cbn [ty_dsubst ty_head_at].
  rewrite (decide_complete _ _ (entails_subst _ _ (decide_sound _ _ Ha) zeta)); reflexivity.
Qed.

(** * Equality at every substitution of dimensions, substituted *)

Lemma csv_dsubst zeta phi Gamma A A' : csv phi Gamma A A' ->
  csv (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof.
  intros H z; rewrite dctx_comp, !ty_dsubst_comp, map_map,
    (map_ext _ _ (Syntax.csubst_comp z zeta)); apply H.
Qed.

(** * Validity, substituted *)

(** A valid pair is valid after any substitution of dimensions. *)
Lemma ckv_dsubst A : forall zeta phi Gamma A', ckv phi Gamma A A' ->
  ckv (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros zeta phi Gamma A' (H & K); (split; [exact (csv_dsubst _ _ _ _ _ H) |]);
    cbn [ckv] in K |- *; rewrite ty_head_at_dsubst.
  1-4, 6: destruct (ty_head_at phi A'); cbn [ty_dsubst ty_head_at]; try contradiction; try exact I.
  1, 2: destruct K as (KA & KB); split; [apply IHA, KA | apply (IHB _ _ (A :: Gamma)), KB].
  1: rewrite cshift_ctx_dsubst, dshift_ctx_dsubst; apply IHA, K.
  cbn [ty_dsubst]; destruct (decide phi a) eqn:Ha.
  { rewrite (decide_complete _ _ (entails_subst _ _ (decide_sound _ _ Ha) zeta)).
    exact (IHT _ _ _ _ K). }
  destruct (ty_head_at phi A') as [| | | | a' T' f' B' |] eqn:Eh; try contradiction.
  destruct K as (E1 & E2 & KT & KB & Hf).
  pose proof (entails_subst _ _ E1 zeta) as E1z; pose proof (entails_subst _ _ E2 zeta) as E2z.
  cbn [map] in E1z, E2z; pose proof (IHT zeta _ _ _ KT) as KTz; cbn [map] in KTz.
  destruct (decide (map (csubst zeta) phi) (csubst zeta a)) eqn:Hza.
  - (* The substitution puts the pair on its cofibration. *)
    pose proof (decide_sound _ _ Hza) as Ha'.
    pose proof (cof_le_cut _ _ Ha') as Hle.
    pose proof (entails_le _ _ _ E1z Hle) as Ha''.
    apply (ckv_head_r _ _ _ _ _ (ckv_le _ _ _ _ _ Hle KTz)).
    + rewrite (ty_head_at_dsubst zeta phi A'), Eh; cbn [ty_dsubst ty_head_at].
      rewrite (decide_complete _ _ Ha''); reflexivity.
    + pose proof (csv_dsubst zeta _ _ _ _ (csv_head _ _ _ (csv_wf_r _ _ _ _ H))) as HG.
      rewrite Eh in HG; cbn [ty_dsubst] in HG.
      pose proof (csv_glue_face _ _ _ _ _ _ (csv_wf_r _ _ _ _ HG) Ha'') as HF.
      exact (csv_sym _ _ _ _ (csv_trans _ _ _ _ _ HG HF)).
  - cbn [ty_dsubst ty_head_at].
    destruct (decide (map (csubst zeta) phi) (csubst zeta a')) eqn:Hza'.
    { pose proof (cof_le_cut _ _ (decide_sound _ _ Hza')) as Hle.
      rewrite (decide_complete _ _ (entails_le _ _ _ E2z Hle)) in Hza; discriminate. }
    split; [exact E1z |]; split; [exact E2z |]; split; [exact KTz |].
    split; [exact (IHB zeta _ _ _ KB) |].
    intros z; change (csubst zeta a :: map (csubst zeta) phi) with (map (csubst zeta) (a :: phi)).
    rewrite dctx_comp, !tm_dsubst_comp, <- ty_dsubst_equiv, ty_dsubst_comp, map_map,
      (map_ext _ _ (Syntax.csubst_comp z zeta)); apply Hf.
Qed.
