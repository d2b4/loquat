(** Irrelevance for validity in D2-W: valid substitutions do
    not depend on the witness of validity of their context, and valid
    contexts, substitutions and types are symmetric and transitive.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d, up to
    transValid; the rest is in MLTTSigmaId_WeakJ.Validity.IrrelevancePER. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIrrelevance, which this file re-exports;
    transValid, a headline theorem, is restated here and proved by the
    library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, LibLogRel.ValidityIrrelevance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity.
From Loquat.LibLogRel Require Export ValidityIrrelevance.

Set Universe Polymorphism.

Lemma transValid `{GenericTypingProperties} {Γ Γ' Γ''} :
  [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ''] -> [||-v Γ ≅ Γ''].
Proof. apply ValidityIrrelevance.transValid. Qed.
