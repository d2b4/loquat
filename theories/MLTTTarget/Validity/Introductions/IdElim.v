(** Validity of D5's eliminator of identity types: substituting valid
    terms into a motive valid over the context of J gives a valid type,
    J maps valid arguments to valid results, and its β rule is valid.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d
    (substIdElimMotive, IdElimValid, IdElimReflValid). The theorems are
    instances of LibLogRel's ValidityIntroIdElimProp, at D5's terms
    and relation, whose header says where its proofs depart from
    LogRel-Coq's; the substitution equations of the context of J's
    motive are proved here by AutoSubst.

    The file is D3's MLTTUniverses.Validity.Introductions.IdElim,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Neutral Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Id IdElim.
From Loquat.MLTTTarget.Validity Require Import Validity Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import Id.
From Loquat.LibLogRel Require ValidityIntroIdElimProp.

Section IdElim.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).
  Local Notation h_escty := (fun _ _ _ _ h => escape_RedTyEq h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation h_var0 := (fun _ _ _ _ h c t => RedTmEq_var0 h c t).

  (** The syntax's equations, and the relation's rules for identity
      types and J. *)
  Local Notation e_id := (fun _ _ _ _ => eq_refl).
  Local Notation e_refl := (fun _ _ _ => eq_refl).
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
      e_id _ RedTyEq RedTmEq h_level h_refl_l); intros; now bsimpl.
  Qed.

  Theorem VTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P ≅ P'] ->
    [Γ ||-v<l> hr ≅ hr' : P[tRefl A x .: x..]] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> e ≅ e' : tId A x y] ->
    [Γ ||-v<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    refine (ValidityIntroIdElimProp.VTmEq_IdElim_prop (Rel := tRel) (Id := tId) (Refl := tRefl)
      (IdElim := tIdElim) e_id e_refl e_elim _ _ _
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans h_wk h_escty
      h_var0 h_id h_elim); intros; now bsimpl.
  Qed.

  (** The β rule of J. *)
  Theorem VTmEq_IdElim_refl {l Γ A A' x y z P hr} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ y : A] -> [Γ ||-v<l> x ≅ z : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P] ->
    [Γ ||-v<l> hr : P[tRefl A x .: x..]] ->
    [Γ ||-v<l> tIdElim A x P hr y (tRefl A' z) ≅ hr : P[tRefl A' z .: y..]].
  Proof.
    refine (ValidityIntroIdElimProp.VTmEq_IdElim_refl_prop (Rel := tRel) (Id := tId)
      (Refl := tRefl) (IdElim := tIdElim) e_id e_refl e_elim _ _
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans
      h_wk h_escty h_esctm h_var0 red
      (fun _ _ _ _ _ _ _ _ tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz =>
        redtm_idElimRefl tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz)
      (fun _ _ _ _ _ _ hA hx => VTmEq_refl hA hx)
      (fun _ _ _ _ _ _ _ h h' r => VTmEq_red_l h h' r)); intros; now bsimpl.
  Qed.

End IdElim.
