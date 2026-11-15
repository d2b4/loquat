(** Validity of D5's empty type: in a valid context, the empty type is
    a valid type at every level, the code [cEmpty j] is a valid term of
    [U j], and the eliminator maps valid arguments to valid results.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Empty.v at commit 9ca549d
    (emptyValid, emptyValidU, emptyElimCongValid). The theorems are
    instances of LibLogRel's ValidityIntroEmptyProp, at D5's terms and
    relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Empty,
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
  Universe Empty.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroEmptyProp.

Section Empty.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').

  Theorem VTyEq_empty {l Γ} : [||-v Γ] -> [Γ ||-v<l> tEmpty].
  Proof.
    exact (ValidityIntroEmptyProp.VTyEq_empty_prop (Empty := tEmpty) (fun _ => eq_refl)
      RedTyEq RedTmEq (fun _ _ wfΓ => RedTyEq_empty wfΓ)).
  Qed.

  Theorem VTmEq_cEmpty {l Γ j} :
    [||-v Γ] -> j < l -> [Γ ||-v<l> cEmpty j : U j].
  Proof.
    exact (ValidityIntroEmptyProp.VTmEq_code_prop (Sort := tSort) (FLaws := FormerLaws_term)
      cEmpty (fun _ _ => eq_refl) RedTyEq RedTmEq (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ wfΓ hj => RedTmEq_cEmpty wfΓ hj)).
  Qed.

  (** The eliminator. *)
  Theorem VTmEq_emptyElim {l Γ P Q e e'} :
    [Γ ,, tEmpty ||-v<l> P ≅ Q] -> [Γ ||-v<l> e ≅ e' : tEmpty] ->
    [Γ ||-v<l> tEmptyElim P e ≅ tEmptyElim Q e' : P[e..]].
  Proof.
    exact (ValidityIntroEmptyProp.VTmEq_emptyElim_prop (Empty := tEmpty) (EmptyElim := tEmptyElim)
      (fun _ => eq_refl) (fun _ _ _ => eq_refl) RedTyEq RedTmEq h_level h_refl_l h_tysym
      h_tmsym h_tmtrans h_conv h_tytrans (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h)
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)
      (fun _ _ _ _ _ _ tyP tyQ cPQ h he => RedTmEq_emptyElim tyP tyQ cPQ h he)).
  Qed.

End Empty.
