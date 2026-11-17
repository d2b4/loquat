(** Structural properties of D5's validity: any relation of the context
    serves, valid convertibility and equality are symmetric and
    transitive and hold at every higher level, terms valid at a type
    are valid at any type valid-convertible to it, a valid type
    extends a valid context, and the last type of a context may be
    replaced by a valid-convertible one, and a variable of a valid
    context is valid at its type. All are instances of LibLogRel's
    ValidityStructuralProp.v, the last of ValidityIntroVarProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Irrelevance.v (irrelevanceSubst, symValidTy and
    the symmetry, transitivity and conversion of valid judgments),
    theories/Validity/Properties.v and theories/Validity/Validity.v
    (validSnoc) and theories/Validity/Introductions/Var.v (varnValid,
    by induction on the context's validity and on the variable's
    position) at commit 9ca549d, for D5's validity.

    The file is D3's MLTTUniverses.Validity.Structural, with its
    imports giving D5's terms and judgments, and with VTyEq_at,
    VTmEq_at, VTyEq_ctx, VTmEq_ctx, VTyEq_ctx_conv and VTmEq_ctx_conv,
    which D5's validity of unit, booleans and sums reads and D3, whose
    readers moved into LibLogRel, no longer states.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityStructuralProp ValidityIntroVarProp.

Section Structural.
  Context `{GenericTypingProperties}.

  (** The library's lemmas at the relation, whose laws they take as
      a class. *)
  Local Notation Lib X := (X RedTyEq RedTmEq _).

  (** ** Any relation of the context serves *)

  Lemma VTyEq_at {l Γ A B S} :
    [Γ ||-v<l> A ≅ B] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ B[σ']].
  Proof. exact (Lib ValidityStructuralProp.VTyEq_at_prop). Qed.

  Lemma VTmEq_at {l Γ t u A S} :
    [Γ ||-v<l> t ≅ u : A] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' ->
      [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> t[σ] ≅ u[σ'] : A[σ]].
  Proof. exact (Lib ValidityStructuralProp.VTmEq_at_prop). Qed.

  Lemma VTyEq_ctx {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [||-v Γ].
  Proof. exact (ValidityStructuralProp.VTyEq_ctx_prop RedTyEq RedTmEq). Qed.

  Lemma VTmEq_ctx {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [||-v Γ].
  Proof. exact (ValidityStructuralProp.VTmEq_ctx_prop RedTyEq RedTmEq). Qed.

  (** The type of valid terms is valid. *)
  Lemma VTmEq_ty {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> A].
  Proof. exact (ValidityStructuralProp.VTmEq_ty_prop RedTyEq RedTmEq). Qed.

  (** ** Symmetry and transitivity *)

  Lemma VTyEq_sym {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> B ≅ A].
  Proof. exact (Lib ValidityStructuralProp.VTyEq_sym_prop). Qed.

  Lemma VTyEq_trans {l l' Γ A B C} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> B ≅ C] -> [Γ ||-v<l> A ≅ C].
  Proof. exact (Lib ValidityStructuralProp.VTyEq_trans_prop). Qed.

  Lemma VTyEq_refl_l {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> A].
  Proof. exact (Lib ValidityStructuralProp.VTyEq_refl_l_prop). Qed.

  Lemma VTmEq_sym {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ t : A].
  Proof. exact (Lib ValidityStructuralProp.VTmEq_sym_prop). Qed.

  Lemma VTmEq_trans {l Γ t u v A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ v : A] -> [Γ ||-v<l> t ≅ v : A].
  Proof.
    exact (ValidityStructuralProp.VTmEq_trans_prop RedTyEq RedTmEq).
  Qed.

  (** ** Levels and conversion *)

  Lemma VTyEq_cumu {l l' Γ A B} :
    l <= l' -> [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> A ≅ B].
  Proof.
    exact (ValidityStructuralProp.VTyEq_cumu_prop RedTyEq RedTmEq).
  Qed.

  Lemma VTmEq_cumu {l l' Γ t u A} :
    l <= l' -> [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l'> t ≅ u : A].
  Proof.
    exact (ValidityStructuralProp.VTmEq_cumu_prop RedTyEq RedTmEq).
  Qed.

  (** Terms valid at a type are valid at a type valid-convertible to
      it, at the level of the latter. *)
  Theorem VTmEq_conv {l l' Γ t u A B} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> t ≅ u : B] -> [Γ ||-v<l> t ≅ u : A].
  Proof. exact (Lib ValidityStructuralProp.VTmEq_conv_prop). Qed.

  (** ** Context extension *)

  Theorem VCtx_snoc {l Γ A} : [Γ ||-v<l> A] -> [||-v Γ ,, A].
  Proof. exact (ValidityStructuralProp.VCtx_snoc_prop RedTyEq RedTmEq). Qed.

  (** ** Conversion of the last type of a context *)

  (** A relation of [Γ ,, A] is one of [Γ' ,, A'] when [Γ] and [Γ']
      share a relation under which [A] and [A'] are reducibly
      convertible. *)
  Lemma VCtx_conv_snoc {l Γ Γ' A A' S S'} :
    VCtx Γ S -> VCtx Γ' S -> VCtx (Γ ,, A) S' ->
    (forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ A'[σ']]) ->
    VCtx (Γ' ,, A') S'.
  Proof. exact (Lib ValidityStructuralProp.VCtx_conv_snoc_prop). Qed.

  Lemma VTyEq_ctx_conv {l Γ Γ' A B S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> A ≅ B] -> [Γ' ||-v<l> A ≅ B].
  Proof. exact (Lib ValidityStructuralProp.VTyEq_ctx_conv_prop). Qed.

  Lemma VTmEq_ctx_conv {l Γ Γ' t u A S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> t ≅ u : A] -> [Γ' ||-v<l> t ≅ u : A].
  Proof. exact (Lib ValidityStructuralProp.VTmEq_ctx_conv_prop). Qed.

  (** ** Variables *)

  (** A variable of a valid context is valid at its type, at the level
      at which the context's validity makes that type reducible. *)
  Theorem VTmEq_var {Γ n A} :
    [||-v Γ] -> in_ctx Γ n A -> exists l, [Γ ||-v<l> tRel n : A].
  Proof. exact (ValidityIntroVarProp.VTmEq_var_prop RedTyEq RedTmEq). Qed.

End Structural.
