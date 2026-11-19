(** Validity of D5's identity types: the identity type of valid
    endpoints is valid, and so are reflexivity and the code [cId] of a
    valid code and endpoints. Then the eliminator: substituting valid
    terms into a motive valid over the context of J gives a valid type,
    J maps valid arguments to valid results, and its β rule is valid.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d (IdValid,
    IdValidU, reflValid; then substIdElimMotive, IdElimValid,
    IdElimReflValid). The code takes its endpoints at the level of its
    universe, as [RedTmEq_cId] does. The theorems are instances of
    LibLogRel's ValidityIntroIdProp and ValidityIntroIdElimProp, at
    D5's terms and relation, the latter's header saying where its
    proofs depart from LogRel-Coq's; the substitution equations of the
    context of J's motive are proved here by AutoSubst.

    The file is D3's MLTTUniverses.Validity.Introductions.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance Neutral Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Id.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.
From Loquat.MLTTTarget.Validity Require Import Validity Expansion.
From Loquat.LibLogRel Require ValidityIntroIdProp ValidityIntroIdElimProp.

Section Id.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_Id := (fun _ _ _ _ _ _ _ _ hA hx hy => RedTyEq_Id hA hx hy).
  Local Notation h_refl := (fun _ _ _ _ _ _ hA hx => RedTmEq_refl hA hx).
  Local Notation h_code := (fun _ _ _ _ _ _ _ _ _ hj ha hx hy => RedTmEq_cId hj ha hx hy).

  Theorem VTyEq_Id {l Γ A A' x x' y y'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> tId A x y ≅ tId A' x' y'].
  Proof.
    exact (ValidityIntroIdProp.VTyEq_Id_prop (Id := tId)
      RedTyEq RedTmEq h_Id).
  Qed.

  Theorem VTmEq_refl {l Γ A A' x x'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ||-v<l> tRefl A x ≅ tRefl A' x' : tId A x x].
  Proof.
    exact (ValidityIntroIdProp.VTmEq_refl_prop (Id := tId) (Refl := tRefl)
      RedTyEq RedTmEq h_Id h_refl).
  Qed.

  (** The code of identity types. *)
  Theorem VTmEq_cId {l Γ j a a' x x' y y'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> x ≅ x' : tEl a] ->
    [Γ ||-v<j> y ≅ y' : tEl a] -> j < l ->
    [Γ ||-v<l> cId a x y ≅ cId a' x' y' : U j].
  Proof.
    exact (ValidityIntroIdProp.VTmEq_code_Id_prop (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl)
      cId (fun _ _ _ _ => eq_refl) RedTyEq RedTmEq
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj) h_code).
  Qed.

End Id.

Section IdElim.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)

  (** The syntax's equations, and the relation's rules for identity
      types and J. *)
  Local Notation e_elim := (fun _ _ _ _ _ _ _ => eq_refl).
  Local Notation h_id := (fun _ _ _ _ _ _ _ _ hA hx hy => RedTyEq_Id hA hx hy).
  Local Notation h_elim := (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hx tyP tyP' cPP' hPQ hhr hy he =>
    RedTmEq_IdElim hA hx tyP tyP' cPP' hPQ hhr hy he).
  Local Notation red := (fun Γ t u A => [Γ |- t ⤳* u : A]).

  Theorem VTyEq_idElimMotive_subst {l Γ A x P P' y y' e e'} :
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P ≅ P'] ->
    [Γ ||-v<l> y ≅ y' : A] -> [Γ ||-v<l> e ≅ e' : tId A x y] ->
    [Γ ||-v<l> P[e .: y..] ≅ P'[e' .: y'..]].
  Proof.
    refine (ValidityIntroIdElimProp.VTyEq_idElimMotive_subst_prop (Rel := tRel) (Id := tId)
      _ RedTyEq RedTmEq); intros; now bsimpl.
  Qed.

  Theorem VTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P ≅ P'] ->
    [Γ ||-v<l> hr ≅ hr' : P[tRefl A x .: x..]] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> e ≅ e' : tId A x y] ->
    [Γ ||-v<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    refine (ValidityIntroIdElimProp.VTmEq_IdElim_prop (Rel := tRel) (Id := tId) (Refl := tRefl)
      (IdElim := tIdElim) e_elim _ _ _
      RedTyEq RedTmEq h_id h_elim); intros; now bsimpl.
  Qed.

  (** The β rule of J. *)
  Theorem VTmEq_IdElim_refl {l Γ A A' x y z P hr} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ y : A] -> [Γ ||-v<l> x ≅ z : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P] ->
    [Γ ||-v<l> hr : P[tRefl A x .: x..]] ->
    [Γ ||-v<l> tIdElim A x P hr y (tRefl A' z) ≅ hr : P[tRefl A' z .: y..]].
  Proof.
    refine (ValidityIntroIdElimProp.VTmEq_IdElim_refl_prop (Rel := tRel) (Id := tId)
      (Refl := tRefl) (IdElim := tIdElim) e_elim _ _
      RedTyEq RedTmEq red
      (fun _ _ _ _ _ _ _ _ tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz =>
        redtm_idElimRefl tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz)
      (fun _ _ _ _ _ _ hA hx => VTmEq_refl hA hx)
      (fun _ _ _ _ _ _ _ h h' r => VTmEq_red_l h h' r)); intros; now bsimpl.
  Qed.

End IdElim.
