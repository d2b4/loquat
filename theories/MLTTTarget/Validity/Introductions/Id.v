(** Validity of D5's identity types: the identity type of valid
    endpoints is valid, and so are reflexivity and the code [cId] of a
    valid code and endpoints.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d (IdValid,
    IdValidU, reflValid). The code takes its endpoints at the level of
    its universe, as [RedTmEq_cId] does. The theorems are instances of
    LibLogRel's ValidityIntroIdProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance
  Conversion Symmetry Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Id.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroIdProp.

Section Id.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation h_Id := (fun _ _ _ _ _ _ _ _ hA hx hy => RedTyEq_Id hA hx hy).
  Local Notation h_refl := (fun _ _ _ _ _ _ hA hx => RedTmEq_refl hA hx).
  Local Notation h_code := (fun _ _ _ _ _ _ _ _ _ hj ha hx hy => RedTmEq_cId hj ha hx hy).

  Theorem VTyEq_Id {l Γ A A' x x' y y'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> tId A x y ≅ tId A' x' y'].
  Proof.
    exact (ValidityIntroIdProp.VTyEq_Id_prop (Id := tId) (fun _ _ _ _ => eq_refl)
      RedTyEq RedTmEq h_level h_refl_l h_Id).
  Qed.

  Theorem VTmEq_refl {l Γ A A' x x'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ||-v<l> tRefl A x ≅ tRefl A' x' : tId A x x].
  Proof.
    exact (ValidityIntroIdProp.VTmEq_refl_prop (Id := tId) (Refl := tRefl) (fun _ _ _ _ => eq_refl)
      (fun _ _ _ => eq_refl) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv
      h_tytrans h_Id h_refl).
  Qed.

  (** The code of identity types. *)
  Theorem VTmEq_cId {l Γ j a a' x x' y y'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> x ≅ x' : tEl a] ->
    [Γ ||-v<j> y ≅ y' : tEl a] -> j < l ->
    [Γ ||-v<l> cId a x y ≅ cId a' x' y' : U j].
  Proof.
    exact (ValidityIntroIdProp.VTmEq_code_Id_prop (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl)
      cId (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) RedTyEq RedTmEq h_level h_refl_l
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj) h_code).
  Qed.

End Id.
