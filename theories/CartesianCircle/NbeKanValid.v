(** Validity of a pair of types at every substitution of dimensions in
    C3's completeness model ([ckv]), with its components, for the Kan
    predicate at every valid line. C1c's [ckv] (its NbeKanLine.v)
    matches the two sides by type former, but C2's [TE_glue_face]
    equates a Glue type with its [T] where the cofibration is entailed.
    So the right side is read by its head under [φ] ([ty_head_at]: Glue
    types whose cofibration [φ] entails are stripped, as C2's [cteq]
    reads its right side by its head at a stage), a left Glue type on
    its cofibration is valid as its [T], and two Glue types off it are
    valid when their cofibrations are interderivable under [φ], their
    [T] valid under the cofibration, their [B] valid, and their
    equivalences equal under the cofibration at every substitution of
    dimensions. This file states [ckv] and the laws that keep [φ] and
    the dimensions: a pair equal to its right head, [ckv] invariant
    under a right side of the same head, monotone in [φ], its left side
    valid, and a valid pair equal. The circle is valid with itself, as
    bool is, since it has no components.

Source: Written here, following C2's NbeKanValid.v (CartesianGlue),
    with a clause at the circle; C2's file follows C1c's NbeKanLine.v
    (CartesianPiSigma), whose [ckv] and [ckv_l] C2's extends with clauses
    at Glue types, option (a) of the design question of 2026-10-22
    (backlog), for the Glue types of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (p. 448), read in the completeness model of
    NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemGlueTy, CartesianCircle.ContextLaws,
    CartesianCircle.Equivalences, CartesianInterval.Decision,
    CartesianInterval.Stability, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability Stages.
From Loquat.CartesianCircle Require Export NbeSemGlueTy.
From Loquat.CartesianCircle Require Import ContextLaws Equivalences.
Import ListNotations.

(** * The head under hypotheses *)

(** [ty_head_at φ A]: [A] with the Glue types whose cofibration [φ]
    entails stripped. *)
Fixpoint ty_head_at (phi : list cof) (A : ty) : ty :=
  match A with
  | TGlue a T _ _ => if decide phi a then ty_head_at phi T else A
  | _ => A
  end.

(** A Glue type along [0 = 0] is stripped under no hypotheses, one
    along a line's end only where that end is assumed. *)
Example ty_head_at_refl f : ty_head_at [] (TGlue (ceq d0 d0) TBool f TBool) = TBool.
Proof. reflexivity. Qed.

Example ty_head_at_end f :
  ty_head_at [] (TGlue (ceq (dvar 0) d0) TBool f TBool) = TGlue (ceq (dvar 0) d0) TBool f TBool /\
  ty_head_at [ceq (dvar 0) d0] (TGlue (ceq (dvar 0) d0) TBool f TBool) = TBool.
Proof. split; reflexivity. Qed.

(** Stronger hypotheses strip what weaker ones strip. *)
Lemma ty_head_at_le psi phi A : cof_le psi phi ->
  ty_head_at psi (ty_head_at phi A) = ty_head_at psi A.
Proof.
  intros Hle; induction A as [| | | | a T IHT f B _ |]; cbn [ty_head_at]; try reflexivity.
  destruct (decide phi a) eqn:Ha; [| reflexivity].
  rewrite IHT, (decide_complete _ _ (entails_le _ _ _ (decide_sound _ _ Ha) Hle)); reflexivity.
Qed.

(** * Equality at every substitution of dimensions *)

Definition csv (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').

Lemma csv_sym phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A' A.
Proof. intros H zeta; exact (csem_ty_sym _ _ _ _ (H zeta)). Qed.

Lemma csv_trans phi Gamma A A' A'' : csv phi Gamma A A' -> csv phi Gamma A' A'' -> csv phi Gamma A A''.
Proof. intros H H' zeta; exact (csem_ty_trans _ _ _ _ _ (H zeta) (H' zeta)). Qed.

Lemma csv_wf_l phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A A.
Proof. intros H zeta; exact (csem_ty_wf_l _ _ _ _ (H zeta)). Qed.

Lemma csv_wf_r phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A' A'.
Proof. intros H zeta; exact (csem_ty_wf_r _ _ _ _ (H zeta)). Qed.

Lemma csv_le psi phi Gamma A A' : cof_le psi phi -> csv phi Gamma A A' -> csv psi Gamma A A'.
Proof. intros Hle H zeta; exact (csem_ty_le _ _ _ _ _ (cof_le_csubst _ _ zeta Hle) (H zeta)). Qed.

(** A valid Glue type whose cofibration [φ] entails is its [T]. *)
Lemma csv_glue_face phi Gamma a T f B : csv phi Gamma (TGlue a T f B) (TGlue a T f B) ->
  entails phi a -> csv phi Gamma (TGlue a T f B) T.
Proof.
  intros H Ha zeta; specialize (H zeta); cbn [ty_dsubst] in H |- *.
  exact (csem_ty_glue_face _ _ _ _ _ _ H (entails_subst _ _ Ha zeta)).
Qed.

(** A valid type is its head. *)
Lemma csv_head phi Gamma A : csv phi Gamma A A -> csv phi Gamma A (ty_head_at phi A).
Proof.
  induction A as [| | | | a T IHT f B _ |]; cbn [ty_head_at]; try exact (fun H => H).
  intros H; destruct (decide phi a) eqn:Ha; [| exact H].
  pose proof (csv_glue_face _ _ _ _ _ _ H (decide_sound _ _ Ha)) as HF.
  exact (csv_trans _ _ _ _ _ HF (IHT (csv_wf_r _ _ _ _ HF))).
Qed.

(** * The validity of a pair *)

(** [ckv φ Γ A A']: [A] and [A'] are equal types in [Γ] under [φ] at
    every substitution of dimensions, and so are their components, the
    right side read by its head under [φ]. *)
Fixpoint ckv (phi : list cof) (Gamma : list ty) (A A' : ty) {struct A} : Prop :=
  csv phi Gamma A A' /\
  match A, ty_head_at phi A' with
  | TBool, TBool => True
  | TS1, TS1 => True
  | TPi A B, TPi A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TSigma A B, TSigma A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TPath A _ _, TPath A' _ _ => ckv (cshift_ctx phi) (dshift_ctx Gamma) A A'
  | TGlue a T f B, H =>
      if decide phi a then ckv phi Gamma T A' else
      match H with
      | TGlue a' T' f' B' =>
          entails (a :: phi) a' /\ entails (a' :: phi) a /\ ckv (a :: phi) Gamma T T' /\
          ckv phi Gamma B B' /\
          (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
             (tm_dsubst zeta f) (tm_dsubst zeta f') (ty_dsubst zeta (equiv T B)))
      | _ => False
      end
  | _, _ => False
  end.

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
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros phi Gamma A' A'' (H & K) Eh HA; (split; [exact (csv_trans _ _ _ _ _ H HA) |]);
    cbn [ckv] in K |- *; try (rewrite <- Eh; exact K).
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

(** Validity is monotone in the hypotheses. *)
Lemma ckv_le A : forall psi phi Gamma A', cof_le psi phi -> ckv phi Gamma A A' -> ckv psi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros psi phi Gamma A' Hle (H & K); (split; [exact (csv_le _ _ _ _ _ Hle H) |]);
    cbn [ckv] in K |- *.
  1-4, 6: rewrite <- (ty_head_at_le _ _ A' Hle);
    destruct (ty_head_at phi A'); cbn [ty_head_at]; try contradiction; try exact I.
  1, 2: destruct K as (KA & KB); split; [exact (IHA _ _ _ _ Hle KA) | exact (IHB _ _ _ _ Hle KB)].
  1: exact (IHA _ _ _ _ (cof_le_shift _ _ Hle) K).
  destruct (decide phi a) eqn:Ha.
  { rewrite (decide_complete _ _ (entails_le _ _ _ (decide_sound _ _ Ha) Hle)).
    exact (IHT _ _ _ _ Hle K). }
  destruct (ty_head_at phi A') as [| | | | a' T' f' B' |] eqn:Eh; try contradiction.
  destruct K as (E1 & E2 & KT & KB & Hf).
  destruct (decide psi a) eqn:Hpa.
  - pose proof (cof_le_cons_r _ _ _ Hle (decide_sound _ _ Hpa)) as Hle1.
    exact (ckv_glue_on_r _ _ _ _ _ _ _ _ _ Hle (csv_wf_r _ _ _ _ H) Eh (entails_le _ _ _ E1 Hle1)
      (IHT _ _ _ _ Hle1 KT)).
  - rewrite <- (ty_head_at_le _ _ A' Hle), Eh; cbn [ty_head_at].
    destruct (decide psi a') eqn:Hpa'.
    { pose proof (cof_le_cons_r _ _ _ Hle (decide_sound _ _ Hpa')) as Hle1.
      rewrite (decide_complete _ _ (entails_le _ _ _ E2 Hle1)) in Hpa; discriminate. }
    pose proof (cof_le_cons _ _ a Hle) as Hlea.
    split; [exact (entails_le _ _ _ E1 Hlea) |].
    split; [exact (entails_le _ _ _ E2 (cof_le_cons _ _ a' Hle)) |].
    split; [exact (IHT _ _ _ _ Hlea KT) |]; split; [exact (IHB _ _ _ _ Hle KB) |].
    intros zeta; exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hlea) (Hf zeta)).
Qed.

(** The left side of a valid pair is valid. *)
Lemma ckv_l A : forall phi Gamma A', ckv phi Gamma A A' -> ckv phi Gamma A A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros phi Gamma A' (H & K); (split; [exact (csv_wf_l _ _ _ _ H) |]);
    cbn [ckv ty_head_at] in K |- *.
  1, 6: exact I.
  1, 2: destruct (ty_head_at phi A'); try contradiction;
    destruct K as (KA & KB); split; [exact (IHA _ _ _ KA) | exact (IHB _ _ _ KB)].
  1: destruct (ty_head_at phi A'); try contradiction; exact (IHA _ _ _ K).
  destruct (decide phi a) eqn:Ha.
  - apply (ckv_head_r _ _ _ _ _ (IHT _ _ _ K)); [cbn [ty_head_at]; rewrite Ha; reflexivity |].
    exact (csv_sym _ _ _ _ (csv_glue_face _ _ _ _ _ _ (csv_wf_l _ _ _ _ H) (decide_sound _ _ Ha))).
  - destruct (ty_head_at phi A'); try contradiction.
    destruct K as (_ & _ & KT & KB & Hf).
    split; [apply entails_head |]; split; [apply entails_head |].
    split; [exact (IHT _ _ _ KT) |]; split; [exact (IHB _ _ _ KB) |].
    intros zeta; exact (csem_tm_trans _ _ _ _ _ _ (Hf zeta) (csem_tm_sym _ _ _ _ _ (Hf zeta))).
Qed.
