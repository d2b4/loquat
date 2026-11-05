(** Irrelevance for validity in D2: valid substitutions do
    not depend on the witness of validity of their context, and valid
    contexts, substitutions and types are symmetric and transitive.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d, up to
    transValid; the rest is in MLTTSigmaId.Validity.IrrelevancePER. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIrrelevance, which this file re-exports;
    transValid, a headline theorem, is restated here and proved by the
    library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.Validity.Validity, LibLogRel.ValidityIrrelevance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.Validity Require Import Validity.
From Loquat.LibLogRel Require Export ValidityIrrelevance.

Set Universe Polymorphism.

Lemma transValid `{GenericTypingProperties} {Γ Γ' Γ''} :
  [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ''] -> [||-v Γ ≅ Γ''].
Proof. apply ValidityIrrelevance.transValid. Qed.
