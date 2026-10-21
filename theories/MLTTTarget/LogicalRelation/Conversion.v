(** Reducible equality in D5's logical relation: the term relation of
    every derivation is reducible equality at its left type
    (LogRel_RedTmEq), and
    reducible equality is transported along reducibly convertible
    types.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, whose
    irrLRConv transports reducible equality along a conversion; here a
    consequence of irrelevance, symmetry and transitivity.

    The file is D3's MLTTUniverses.LogicalRelation.Conversion,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.TransitivityCases, .Irrelevance,
    .Symmetry, .Transitivity.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import TransitivityCases
  Irrelevance Symmetry Transitivity.

Section Conversion.
  Context `{GenericTypingProperties}.

  (** ** Term relations as reducible equality *)

  (** The term relation of a derivation is reducible equality at its
      left type. *)
  Lemma LogRel_RedTmEq {l Γ A B R} :
    LogRel l Γ A B R -> RelEquiv R (fun t u => [Γ ||-<l> t ≅ u : A]).
  Proof.
    intros h t u; split.
    - intros hR; exists R; split; [|exact hR].
      exact (proj1 (LogRel_trans h (LogRel_sym h))).
    - intros [R' [h' hR']]; exact (proj1 (LogRel_irrel h' h t u) hR').
  Qed.

  Lemma RedTyEq_LogRel {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> LogRel l Γ A B (fun t u => [Γ ||-<l> t ≅ u : A]).
  Proof. intros [R h]; exact (LR_rel_equiv h (LogRel_RedTmEq h)). Qed.

  Lemma RedTyEq_refl_l {l Γ A B} : [Γ ||-<l> A ≅ B] -> [Γ ||-<l> A].
  Proof. intros h; exact (RedTyEq_trans h (RedTyEq_sym h)). Qed.

  (** ** Conversion *)

  (** Reducible equality at a type is reducible equality at every type
      reducibly convertible to it. *)
  Lemma RedTmEq_conv {l l' Γ t u A B} :
    [Γ ||-<l> A ≅ B] -> [Γ ||-<l'> t ≅ u : B] -> [Γ ||-<l> t ≅ u : A].
  Proof.
    intros [R h] [R' [h' hR']]; exists R; split.
    - exact (proj1 (LogRel_trans h (LogRel_sym h))).
    - exact (proj2 (LogRel_irrel_right h h' t u) hR').
  Qed.

  Lemma RedTmEq_refl_l {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> [Γ ||-<l> t : A].
  Proof. intros h; exact (RedTmEq_trans h (RedTmEq_sym h)). Qed.

End Conversion.
