(** Structural properties of D5's validity: any relation of the context
    serves, valid convertibility and equality are symmetric and
    transitive and hold at every higher level, terms valid at a type
    are valid at any type valid-convertible to it, a valid type
    extends a valid context, and the last type of a context may be
    replaced by a valid-convertible one. All are instances of
    LibLogRel's ValidityStructuralProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Irrelevance.v (irrelevanceSubst, symValidTy and
    the symmetry, transitivity and conversion of valid judgments),
    theories/Validity/Properties.v and theories/Validity/Validity.v
    (validSnoc) at commit 9ca549d, for D5's validity.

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
From Loquat.MLTTTarget.LogicalRelation Require Import Symmetry
  Transitivity Cumulativity Irrelevance Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityStructuralProp.

Section Structural.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation At X := (X RedTyEq RedTmEq h_level h_refl_l).
  Local Notation Sym X := (X RedTyEq RedTmEq h_tysym h_tmsym h_conv).
  Local Notation Laws X :=
    (X RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans).

  (** ** Any relation of the context serves *)

  Lemma VTyEq_at {l Γ A B S} :
    [Γ ||-v<l> A ≅ B] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ B[σ']].
  Proof. exact (At ValidityStructuralProp.VTyEq_at_prop). Qed.

  Lemma VTmEq_at {l Γ t u A S} :
    [Γ ||-v<l> t ≅ u : A] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' ->
      [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> t[σ] ≅ u[σ'] : A[σ]].
  Proof. exact (At ValidityStructuralProp.VTmEq_at_prop). Qed.

  Lemma VTyEq_ctx {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [||-v Γ].
  Proof. exact (ValidityStructuralProp.VTyEq_ctx_prop RedTyEq RedTmEq). Qed.

  Lemma VTmEq_ctx {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [||-v Γ].
  Proof. exact (ValidityStructuralProp.VTmEq_ctx_prop RedTyEq RedTmEq). Qed.

  (** The type of valid terms is valid. *)
  Lemma VTmEq_ty {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> A].
  Proof. exact (ValidityStructuralProp.VTmEq_ty_prop RedTyEq RedTmEq). Qed.

  (** ** Symmetry and transitivity *)

  Lemma VTyEq_sym {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> B ≅ A].
  Proof. exact (Sym ValidityStructuralProp.VTyEq_sym_prop). Qed.

  Lemma VTyEq_trans {l l' Γ A B C} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> B ≅ C] -> [Γ ||-v<l> A ≅ C].
  Proof. exact (Laws ValidityStructuralProp.VTyEq_trans_prop). Qed.

  Lemma VTyEq_refl_l {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> A].
  Proof. exact (Laws ValidityStructuralProp.VTyEq_refl_l_prop). Qed.

  Lemma VTmEq_sym {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ t : A].
  Proof. exact (Sym ValidityStructuralProp.VTmEq_sym_prop). Qed.

  Lemma VTmEq_trans {l Γ t u v A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ v : A] -> [Γ ||-v<l> t ≅ v : A].
  Proof.
    exact (ValidityStructuralProp.VTmEq_trans_prop RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym
      h_tmtrans h_conv).
  Qed.

  (** ** Levels and conversion *)

  Lemma VTyEq_cumu {l l' Γ A B} :
    l <= l' -> [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> A ≅ B].
  Proof.
    exact (ValidityStructuralProp.VTyEq_cumu_prop RedTyEq RedTmEq (fun _ _ _ _ _ hl h => RedTyEq_cumu hl h)).
  Qed.

  Lemma VTmEq_cumu {l l' Γ t u A} :
    l <= l' -> [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l'> t ≅ u : A].
  Proof.
    exact (ValidityStructuralProp.VTmEq_cumu_prop RedTyEq RedTmEq (fun _ _ _ _ _ hl h => RedTyEq_cumu hl h)
      (fun _ _ _ _ _ _ hl h => RedTmEq_cumu hl h)).
  Qed.

  (** Terms valid at a type are valid at a type valid-convertible to
      it, at the level of the latter. *)
  Theorem VTmEq_conv {l l' Γ t u A B} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> t ≅ u : B] -> [Γ ||-v<l> t ≅ u : A].
  Proof. exact (Laws ValidityStructuralProp.VTmEq_conv_prop). Qed.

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
  Proof. exact (Laws ValidityStructuralProp.VCtx_conv_snoc_prop). Qed.

  Lemma VTyEq_ctx_conv {l Γ Γ' A B S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> A ≅ B] -> [Γ' ||-v<l> A ≅ B].
  Proof. exact (At ValidityStructuralProp.VTyEq_ctx_conv_prop). Qed.

  Lemma VTmEq_ctx_conv {l Γ Γ' t u A S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> t ≅ u : A] -> [Γ' ||-v<l> t ≅ u : A].
  Proof. exact (At ValidityStructuralProp.VTmEq_ctx_conv_prop). Qed.

End Structural.
