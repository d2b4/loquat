(** The motives of the fundamental lemma of C2-Plain's completeness
    model (NbeFundamental.v): a context is valid type by type at every
    depth; an equality of types is semantic, both sides valid at every
    depth; a typing is semantic, with its type valid at every depth and,
    for a split, the premises of [T_split] that the rules of splits
    read; an equality of terms is semantic, with its type valid at
    every depth. Their laws of equivalence and conversion, and the
    parts of a valid Glue type.

    Source: Written here, following C2's NbeFundMotive.v (CartesianGlue)
    for the fragment. Departure: C2's motives hold at every
    substitution of dimensions, for its rules under a binder of a
    dimension and its Kan composition; C2-Plain has neither, so its
    motives are the semantic judgments themselves, at the stages that
    satisfy the hypotheses, which compose. C2's file follows Hu, Jang
    and Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §6.4, Theorem 6.7 (fundamental), p. 29,
    published version.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeValid, CartesianGlue_Plain.Typing,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeValid.
Import ListNotations.

(** * The motives *)

Fixpoint cvctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma => cvctx phi Gamma /\ cv_ty phi Gamma A
  end.

Definition cv_tyeq (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  csem_ty_eq phi Gamma A A' /\ cv_ty phi Gamma A /\ cv_ty phi Gamma A'.

(** The premises of [T_split] that [E_split] and [E_split_r] read. *)
Definition csplit_coh (phi : list cof) (Gamma : list ty) (e : tm) (A : ty) : Prop :=
  forall a t b u, e = tsplit a t b u ->
  entails phi (cor a b) /\ csem_has_ty (b :: phi) Gamma u A /\
  csem_tm_eq (b :: a :: phi) Gamma t u A.

Definition cv_typing (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  csem_has_ty phi Gamma t A /\ csplit_coh phi Gamma t A /\ cv_ty phi Gamma A.

Definition cv_tmeq (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  csem_tm_eq phi Gamma t u A /\ cv_ty phi Gamma A.

(** A typing of a term that is not a split. *)
Lemma cv_typing_intro phi Gamma t A : csem_has_ty phi Gamma t A -> cv_ty phi Gamma A ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> cv_typing phi Gamma t A.
Proof.
  intros H HA Hs; split; [exact H | split; [| exact HA]].
  intros a t1 b u E; destruct (Hs _ _ _ _ E).
Qed.

(** * Contexts *)

Lemma cvctx_csem phi Gamma : cvctx phi Gamma -> csem_ctx phi Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; intros H; [apply csem_ctx_nil |].
  destruct H as (HG & HA); exact (csem_ctx_cons _ _ _ (IH HG) (proj1 HA)).
Qed.

Lemma cvctx_var phi Gamma n A : cvctx phi Gamma -> in_ctx Gamma n A -> cv_ty phi Gamma A.
Proof.
  intros H Hin; revert H; induction Hin as [Gamma B | Gamma A B n Hin IH]; intros (HG & HB).
  - exact (cv_ty_wk _ _ _ _ (proj1 HB) HB).
  - exact (cv_ty_wk _ _ _ _ (proj1 HB) (IH HG)).
Qed.

(** * The parts of a valid Glue type *)

Lemma cv_glue_parts phi Gamma a T f g B : cv_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  cv_ty (a :: phi) Gamma T /\ cv_ty phi Gamma B /\
  csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B).
Proof.
  intros (_ & HT & HB & f0 & g0 & E & Hf); unfold qeqv in E; injection E as -> ->.
  exact (conj HT (conj HB Hf)).
Qed.

(** * Equivalence and conversion *)

Lemma csem_tm_r phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_has_ty phi Gamma u A.
Proof. intros H; exact (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ H)). Qed.

Lemma cv_tyeq_refl phi Gamma A : cv_ty phi Gamma A -> cv_tyeq phi Gamma A A.
Proof. intros H; exact (conj (proj1 H) (conj H H)). Qed.

Lemma cv_tyeq_sym phi Gamma A A' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A.
Proof. intros (H & K & K'); exact (conj (csem_ty_sym _ _ _ _ H) (conj K' K)). Qed.

Lemma cv_tyeq_trans phi Gamma A A' A'' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A'' ->
  cv_tyeq phi Gamma A A''.
Proof.
  intros (H & K & _) (H' & _ & K''); exact (conj (csem_ty_trans _ _ _ _ _ H H') (conj K K'')).
Qed.

Lemma csplit_coh_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  csplit_coh phi Gamma t A -> csplit_coh phi Gamma t B.
Proof.
  intros (HAB & _) H a t1 b u E; destruct (H _ _ _ _ E) as (Hab & Hu & Htu).
  split; [exact Hab | split].
  - exact (csem_tm_conv _ _ _ _ _ _ Hu (csem_ty_le _ _ _ _ _ (cof_le_tl _ _) HAB)).
  - exact (csem_tm_conv _ _ _ _ _ _ Htu (csem_ty_le _ _ _ _ _ (cof_le_tl2 _ _ _) HAB)).
Qed.

Lemma cv_typing_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  cv_typing phi Gamma t A -> cv_typing phi Gamma t B.
Proof.
  intros HAB (H & Hs & _); split; [exact (csem_tm_conv _ _ _ _ _ _ H (proj1 HAB)) |].
  exact (conj (csplit_coh_conv _ _ _ _ _ HAB Hs) (proj2 (proj2 HAB))).
Qed.

Lemma cv_tmeq_sym phi Gamma t u A : cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma u t A.
Proof. intros (H & K); exact (conj (csem_tm_sym _ _ _ _ _ H) K). Qed.

Lemma cv_tmeq_trans phi Gamma t u v A : cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma u v A ->
  cv_tmeq phi Gamma t v A.
Proof. intros (H & K) (H' & _); exact (conj (csem_tm_trans _ _ _ _ _ _ H H') K). Qed.

Lemma cv_tmeq_conv phi Gamma t u A B : cv_tyeq phi Gamma A B ->
  cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma t u B.
Proof.
  intros HAB (H & _); exact (conj (csem_tm_conv _ _ _ _ _ _ H (proj1 HAB)) (proj2 (proj2 HAB))).
Qed.
