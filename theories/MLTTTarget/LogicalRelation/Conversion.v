(** Reducible equality in D5's logical relation: the term relation of
    every derivation is reducible equality at its left type
    (LogRel_RedTmEq), and reducible equality is transported along
    reducibly convertible types. The lemmas are generic over the terms
    and the relation and come from LibLogRel.LogRelConversionProp,
    abbreviated here at this system's relation, its symmetry,
    transitivity and irrelevance, and its closure under equivalent term
    relations; conversion (RedTmEq_conv), a headline theorem, is
    restated here and proved by the library's.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, whose
    irrLRConv transports reducible equality along a conversion; here a
    consequence of irrelevance, symmetry and transitivity.

    The file is D3's MLTTUniverses.LogicalRelation.Conversion,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import TransitivityCases
  Irrelevance Symmetry Transitivity.
From Loquat.LibLogRel Require LogRelConversionProp.

(** LibLogRel's lemmas at this system's relation. *)
Notation LogRel_RedTmEq := (LogRelConversionProp.LogRel_RedTmEq_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')).
Notation RedTyEq_LogRel := (LogRelConversionProp.RedTyEq_LogRel_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')
  (fun _ _ _ _ _ _ h e => LR_rel_equiv h e)).
Notation RedTyEq_refl_l := (LogRelConversionProp.RedTyEq_refl_l_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')).
Notation RedTmEq_refl_l := (LogRelConversionProp.RedTmEq_refl_l_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')).

(** Conversion, a headline theorem, restated at this system's notation. *)
Section Conversion.
  Context `{GenericTypingProperties}.

  (** Reducible equality at a type is reducible equality at every type
      reducibly convertible to it. *)
  Lemma RedTmEq_conv {l l' Γ t u A B} :
    [Γ ||-<l> A ≅ B] -> [Γ ||-<l'> t ≅ u : B] -> [Γ ||-<l> t ≅ u : A].
  Proof.
    exact (LogRelConversionProp.RedTmEq_conv_prop LogRel
      (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel_right h h')).
  Qed.

End Conversion.
