(** The relation of a valid context of D5 relates the identity
    substitution to itself, so a valid context is well-formed, and
    valid types and terms are reducible, hence well-typed and
    convertible. The first three are instances of LibLogRel's
    ValidityEscapeProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d: its soundCtxId
    and idSubst (the identity substitution is valid), escapeValidTy
    and escapeValidTm, for D5's validity, by induction on the
    context's validity.

    The file is D3's MLTTUniverses.Validity.Escape,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Neutral Weakening.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityEscapeProp.

Section Escape.
  Context `{GenericTypingProperties}.

  (** A valid context is well-formed, and its relation relates the
      identity substitution to itself. *)
  Lemma VCtx_id {Γ S} : VCtx Γ S -> inhabited ([|- Γ]) /\ S Γ tRel tRel.
  Proof.
    exact (ValidityEscapeProp.VCtx_id_prop RedTyEq RedTmEq (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
  Qed.

  (** Valid types and terms are reducible, at the identity
      substitution. *)
  Lemma VTyEq_RedTyEq {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-<l> A ≅ B].
  Proof.
    exact (ValidityEscapeProp.VTyEq_RedTyEq_prop RedTyEq RedTmEq (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
  Qed.

  Lemma VTmEq_RedTmEq {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-<l> t ≅ u : A].
  Proof.
    exact (ValidityEscapeProp.VTmEq_RedTmEq_prop RedTyEq RedTmEq (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
  Qed.

  (** So valid types and terms are well-typed and convertible. *)
  Theorem VTyEq_escape {l Γ A B} :
    [Γ ||-v<l> A ≅ B] -> inhabited (TypeConvWf Γ A B).
  Proof. intros h; exact (escape_RedTyEq (VTyEq_RedTyEq h)). Qed.

  Theorem VTmEq_escape {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> inhabited (TermConvWf Γ A t u).
  Proof. intros h; exact (escape_RedTmEq (VTmEq_RedTmEq h)). Qed.

End Escape.
