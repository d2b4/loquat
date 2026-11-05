(** Validity of a pair of types at every substitution of dimensions in
    C4's completeness model ([ckv]), with its components, for the Kan
    predicate at every valid line (C4's Norm, part (n3d8g7b1),
    docs/plans/c4-norm.md). The right side is read by its head under
    [φ] ([ty_head_at]: Glue types whose cofibration [φ] entails are
    stripped; NbeHeadAt.v), a left Glue type on its cofibration is valid as its
    [T], and two Glue types off it are valid when their cofibrations
    are interderivable under [φ], their [T] valid under the
    cofibration, their [B] valid, and their equivalences equal under
    the cofibration at every substitution of dimensions. The universes
    are valid with each other, as bool is, since they have no
    components. A decoding is valid with any type it equals at every
    substitution of dimensions, when its term is of a universe at every
    substitution of dimensions (part (n3d8g7c5b3b2), so that the Kan
    predicate at it comes from the relation at the universe,
    NbeKanLineEl.v), and a type with a decoding as its right
    head when its own components are valid with themselves and the
    decoding's term is of a universe at every substitution of
    dimensions ([cuniv_tm]; part (n3d8g7c5b3c1), so that the Kan
    predicate against it comes from the predicate's symmetry): the Kan
    predicate at a decoding comes from the codes it reads, not from
    syntactic components (decision of 2026-11-01 on the clauses of
    [ckv] at [TEl]). This file states [ckv] and the laws that keep [φ]
    and the dimensions: a pair equal to its right head, [ckv] invariant
    under a right side of the same head, monotone in [φ], its left side
    valid, and a valid pair equal.

    Source: Written here, following C3's NbeKanValid.v
    (CartesianCircle), with clauses at the universes and at decodings,
    new, and [ckv_el_r], new, which gives the clause with a decoding on
    the right from the left side's validity with itself. C3's file
    follows C2's NbeKanValid.v (CartesianGlue), for the Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    (p. 448), read in the completeness model of NbePer.v at judgment
    level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeHeadAt,
    CartesianUniverses.ContextLaws, CartesianUniverses.Equivalences,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeHeadAt.
From Loquat.CartesianUniverses Require Import ContextLaws Equivalences.
Import ListNotations.

(** * The validity of a pair *)

(** [cuniv_tm φ Γ t]: [t] is of a universe, at one level, at every
    substitution of dimensions. *)
Definition cuniv_tm (phi : list cof) (Gamma : list ty) (t : tm) : Prop :=
  exists j, forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (TU j).

(** [ckv φ Γ A A']: [A] and [A'] are equal types in [Γ] under [φ] at
    every substitution of dimensions, and so are their components, the
    right side read by its head under [φ]; a decoding's term, on either
    side, is of a universe; against a decoding, the components of the
    left side are valid with themselves. *)
Fixpoint ckv (phi : list cof) (Gamma : list ty) (A A' : ty) {struct A} : Prop :=
  csv phi Gamma A A' /\
  match A, ty_head_at phi A' with
  | TEl t, _ => cuniv_tm phi Gamma t
  | TBool, TBool => True
  | TS1, TS1 => True
  | TU _, TU _ => True
  | TPi A B, TPi A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TPi A B, TEl t' => ckv phi Gamma A A /\ ckv phi (A :: Gamma) B B /\ cuniv_tm phi Gamma t'
  | TSigma A B, TSigma A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TSigma A B, TEl t' => ckv phi Gamma A A /\ ckv phi (A :: Gamma) B B /\ cuniv_tm phi Gamma t'
  | TPath A _ _, TPath A' _ _ => ckv (cshift_ctx phi) (dshift_ctx Gamma) A A'
  | TPath A _ _, TEl t' => ckv (cshift_ctx phi) (dshift_ctx Gamma) A A /\ cuniv_tm phi Gamma t'
  | TGlue a T f B, H =>
      if decide phi a then ckv phi Gamma T A' else
      match H with
      | TGlue a' T' f' B' =>
          entails (a :: phi) a' /\ entails (a' :: phi) a /\ ckv (a :: phi) Gamma T T' /\
          ckv phi Gamma B B' /\
          (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
             (tm_dsubst zeta f) (tm_dsubst zeta f') (ty_dsubst zeta (equiv T B)))
      | TEl t' =>
          ckv (a :: phi) Gamma T T /\ ckv phi Gamma B B /\
          (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
             (tm_dsubst zeta f) (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))) /\
          cuniv_tm phi Gamma t'
      | _ => False
      end
  | _, TEl t' => cuniv_tm phi Gamma t'
  | _, _ => False
  end.

(** A decoding of a term of a universe at every substitution of
    dimensions is valid with a type it equals; [bool] with a decoding
    of such a term it equals. *)
Example ckv_el phi Gamma t j A' : csv phi Gamma (TEl t) A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (TU j)) ->
  ckv phi Gamma (TEl t) A'.
Proof. intros H Ht; exact (conj H (ex_intro _ j Ht)). Qed.

Example ckv_bool_el phi Gamma t : csv phi Gamma TBool (TEl t) -> cuniv_tm phi Gamma t ->
  ckv phi Gamma TBool (TEl t).
Proof. intros H Ht; exact (conj H Ht). Qed.

(** A valid pair is equal at every substitution of dimensions. *)
Lemma ckv_csv phi Gamma A A' : ckv phi Gamma A A' -> csv phi Gamma A A'.
Proof. destruct A; intros HK; exact (proj1 HK). Qed.

(** A valid pair is a pair of equal types. *)
Lemma ckv_eq phi Gamma A A' : ckv phi Gamma A A' -> csem_ty_eq phi Gamma A A'.
Proof.
  intros HK; pose proof (ckv_csv _ _ _ _ HK dvar) as H.
  rewrite dctx_id, !ty_dsubst_id, map_csubst_id in H; exact H.
Qed.

(** The validity of a pair reads its right side only by its head. *)
Lemma ckv_head_r A : forall phi Gamma A' A'', ckv phi Gamma A A' ->
  ty_head_at phi A' = ty_head_at phi A'' -> csv phi Gamma A' A'' -> ckv phi Gamma A A''.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t];
    intros phi Gamma A' A'' (H & K) Eh HA; (split; [exact (csv_trans _ _ _ _ _ H HA) |]);
    cbn [ckv] in K |- *; try exact I; try exact K; try (rewrite <- Eh; exact K).
  destruct (decide phi a); [exact (IHT _ _ _ _ K Eh HA) | rewrite <- Eh; exact K].
Qed.

(** A right Glue type whose cofibration holds is valid where its [T]
    is. *)
Lemma ckv_glue_on_r psi phi Gamma A A' a' T' f' B' : cof_le psi phi ->
  csv phi Gamma A' A' -> ty_head_at phi A' = TGlue a' T' f' B' -> entails psi a' ->
  ckv psi Gamma A T' -> ckv psi Gamma A A'.
Proof.
  intros Hle HA' Eh Ha' K; apply (ckv_head_r _ _ _ _ _ K).
  - rewrite <- (ty_head_at_le _ _ A' Hle), Eh; cbn [ty_head_at].
    rewrite (decide_complete _ _ Ha'); reflexivity.
  - pose proof (csv_le _ _ _ _ _ Hle (csv_head _ _ _ HA')) as HG; rewrite Eh in HG.
    pose proof (csv_glue_face _ _ _ _ _ _ (csv_wf_r _ _ _ _ HG) Ha') as HF.
    exact (csv_sym _ _ _ _ (csv_trans _ _ _ _ _ HG HF)).
Qed.

(** The left side of a valid pair is valid. *)
Lemma ckv_l A : forall phi Gamma A', ckv phi Gamma A A' -> ckv phi Gamma A A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t];
    intros phi Gamma A' (H & K); (split; [exact (csv_wf_l _ _ _ _ H) |]);
    cbn [ckv ty_head_at] in K |- *; [| | | | | exact I | exact I | exact K].
  1: exact I.
  1, 2: destruct (ty_head_at phi A'); try contradiction;
    [destruct K as (KA & KB) | destruct K as (KA & KB & _)];
    split; first [exact (IHA _ _ _ KA) | exact (IHB _ _ _ KB)].
  1: destruct (ty_head_at phi A'); try contradiction; [exact (IHA _ _ _ K) | exact (IHA _ _ _ (proj1 K))].
  destruct (decide phi a) eqn:Ha.
  - apply (ckv_head_r _ _ _ _ _ (IHT _ _ _ K)); [cbn [ty_head_at]; rewrite Ha; reflexivity |].
    exact (csv_sym _ _ _ _ (csv_glue_face _ _ _ _ _ _ (csv_wf_l _ _ _ _ H) (decide_sound _ _ Ha))).
  - destruct (ty_head_at phi A'); try contradiction.
    + destruct K as (_ & _ & KT & KB & Hf).
      split; [apply entails_head |]; split; [apply entails_head |].
      split; [exact (IHT _ _ _ KT) |]; split; [exact (IHB _ _ _ KB) |].
      intros zeta; exact (csem_tm_trans _ _ _ _ _ _ (Hf zeta) (csem_tm_sym _ _ _ _ _ (Hf zeta))).
    + destruct K as (KT & KB & Hf & _).
      split; [apply entails_head |]; split; [apply entails_head |].
      split; [exact KT |]; split; [exact KB | exact Hf].
Qed.

(** A type valid with itself is valid with a type whose head is a
    decoding of a term of a universe and which it equals. *)
Lemma ckv_el_r A : forall phi Gamma A' t, ckv phi Gamma A A -> csv phi Gamma A A' ->
  ty_head_at phi A' = TEl t -> cuniv_tm phi Gamma t -> ckv phi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t0];
    intros phi Gamma A' t (_ & K) H Eh Ht; (split; [exact H |]); cbn [ckv ty_head_at] in K |- *;
    try rewrite Eh; try exact Ht; try exact K; try exact (conj K Ht);
    try exact (conj (proj1 K) (conj (proj2 K) Ht)).
  destruct (decide phi a) eqn:Ha;
    [| destruct K as (_ & _ & KT & KB & Hf); exact (conj KT (conj KB (conj Hf Ht)))].
  pose proof (csv_glue_face _ _ _ _ _ _ (csv_wf_l _ _ _ _ H) (decide_sound _ _ Ha)) as HF.
  exact (IHT _ _ _ _ (ckv_l _ _ _ _ K) (csv_trans _ _ _ _ _ (csv_sym _ _ _ _ HF) H) Eh Ht).
Qed.

(** Validity is monotone in the hypotheses. *)
Lemma cuniv_tm_le psi phi Gamma t : cof_le psi phi -> cuniv_tm phi Gamma t -> cuniv_tm psi Gamma t.
Proof.
  intros Hle (j & Ht); exists j; intros zeta.
  exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hle) (Ht zeta)).
Qed.

Lemma ckv_le A : forall psi phi Gamma A', cof_le psi phi -> ckv phi Gamma A A' -> ckv psi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t];
    intros psi phi Gamma A' Hle (H & K); (split; [exact (csv_le _ _ _ _ _ Hle H) |]);
    cbn [ckv] in K |- *; [| | | | | | | exact (cuniv_tm_le _ _ _ _ Hle K)].
  1-4, 6, 7: rewrite <- (ty_head_at_le _ _ A' Hle);
    destruct (ty_head_at phi A'); cbn [ty_head_at]; try contradiction; try exact I;
    try exact (cuniv_tm_le _ _ _ _ Hle K).
  1, 3: destruct K as (KA & KB); split; [exact (IHA _ _ _ _ Hle KA) | exact (IHB _ _ _ _ Hle KB)].
  1, 2: destruct K as (KA & KB & Ht); split; [exact (IHA _ _ _ _ Hle KA) |];
    split; [exact (IHB _ _ _ _ Hle KB) | exact (cuniv_tm_le _ _ _ _ Hle Ht)].
  1: exact (IHA _ _ _ _ (cof_le_shift _ _ Hle) K).
  1: exact (conj (IHA _ _ _ _ (cof_le_shift _ _ Hle) (proj1 K)) (cuniv_tm_le _ _ _ _ Hle (proj2 K))).
  destruct (decide phi a) eqn:Ha.
  { rewrite (decide_complete _ _ (entails_le _ _ _ (decide_sound _ _ Ha) Hle)).
    exact (IHT _ _ _ _ Hle K). }
  destruct (ty_head_at phi A') as [| | | | a' T' f' B' | | | t'] eqn:Eh; try contradiction.
  - destruct K as (E1 & E2 & KT & KB & Hf).
    destruct (decide psi a) eqn:Hpa.
    + pose proof (cof_le_cons_r _ _ _ Hle (decide_sound _ _ Hpa)) as Hle1.
      exact (ckv_glue_on_r _ _ _ _ _ _ _ _ _ Hle (csv_wf_r _ _ _ _ H) Eh (entails_le _ _ _ E1 Hle1)
        (IHT _ _ _ _ Hle1 KT)).
    + rewrite <- (ty_head_at_le _ _ A' Hle), Eh; cbn [ty_head_at].
      destruct (decide psi a') eqn:Hpa'.
      { pose proof (cof_le_cons_r _ _ _ Hle (decide_sound _ _ Hpa')) as Hle1.
        rewrite (decide_complete _ _ (entails_le _ _ _ E2 Hle1)) in Hpa; discriminate. }
      pose proof (cof_le_cons _ _ a Hle) as Hlea.
      split; [exact (entails_le _ _ _ E1 Hlea) |].
      split; [exact (entails_le _ _ _ E2 (cof_le_cons _ _ a' Hle)) |].
      split; [exact (IHT _ _ _ _ Hlea KT) |]; split; [exact (IHB _ _ _ _ Hle KB) |].
      intros zeta; exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hlea) (Hf zeta)).
  - destruct K as (KT & KB & Hf & Ht).
    destruct (decide psi a) eqn:Hpa.
    + pose proof (cof_le_cons_r _ _ _ Hle (decide_sound _ _ Hpa)) as Hle1.
      pose proof (IHT _ _ _ _ Hle1 KT) as KT1.
      assert (HF : csv psi Gamma (TGlue a T f B) T)
        by exact (csv_glue_face _ _ _ _ _ _ (csv_wf_l _ _ _ _ (csv_le _ _ _ _ _ Hle H)) (decide_sound _ _ Hpa)).
      apply (ckv_el_r _ _ _ _ t' KT1).
      * exact (csv_trans _ _ _ _ _ (csv_sym _ _ _ _ HF) (csv_le _ _ _ _ _ Hle H)).
      * rewrite <- (ty_head_at_le _ _ A' Hle), Eh; reflexivity.
      * exact (cuniv_tm_le _ _ _ _ Hle Ht).
    + rewrite <- (ty_head_at_le _ _ A' Hle), Eh; cbn [ty_head_at].
      pose proof (cof_le_cons _ _ a Hle) as Hlea.
      split; [exact (IHT _ _ _ _ Hlea KT) |]; split; [exact (IHB _ _ _ _ Hle KB) |].
      split; [| exact (cuniv_tm_le _ _ _ _ Hle Ht)].
      intros zeta; exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hlea) (Hf zeta)).
Qed.
