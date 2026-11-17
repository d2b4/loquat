(** Validity of the rules for pairs: the projections of a pair compute
    to its components, pairs and their congruence are valid, and so is η
    for Σ types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d, its
    section PairRed; the rest of that file is in
    MLTTSigmaId_WeakJ.Validity.Introductions.Sigma. The lemmas are generic
    over the terms and come from LibLogRel.ValidityIntroSigmaPair, which
    this file re-exports; pairCongValid and sigEtaValid, headline
    theorems, are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Sigma.
From Loquat.LibLogRel Require Export ValidityIntroSigmaPair.

Set Universe Polymorphism.

Lemma pairCongValid `{GenericTypingProperties} {Γ Γ' A A' B B' a a' b b' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [ Γ ||-v<l> A ≅ A' | VΓ ])
    (VB : [ Γ ,, A ||-v<l> B ≅ B' | validSnoc VΓ VA])
    (Va : [Γ ||-v<l> a ≅ a' : A | VΓ | VA])
    (Vb : [Γ ||-v<l> b ≅ b' : B[a..] | VΓ | substS VB Va]) :
    [Γ ||-v<l> tPair A B a b ≅ tPair A' B' a' b' : _ | VΓ | SigValid VΓ VA VB].
Proof. exact (ValidityIntroSigmaPair.pairCongValid VΓ VA VB Va Vb). Qed.

Lemma sigEtaValid `{GenericTypingProperties} {Γ A B p l}
    (VΓ : [||-v Γ])
    (VA : [ Γ ||-v<l> A | VΓ ])
    (VB : [ Γ ,, A ||-v<l> B | validSnoc VΓ VA])
    (Vp : [Γ ||-v<l> p : _ | VΓ | SigValid VΓ VA VB]) :
    [Γ ||-v<l> tPair A B (tFst p) (tSnd p) ≅ p : _ | VΓ | SigValid VΓ VA VB].
Proof. exact (ValidityIntroSigmaPair.sigEtaValid VΓ VA VB Vp). Qed.
