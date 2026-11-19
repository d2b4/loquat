(** Validity of the rules for Σ types: the type former and its
    congruence, at a type level and in the universe, the projections,
    the projections of a pair computing to its components, pairs and
    their congruence, and η for Σ types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroSigma (up to section ProjRed) and
    LibLogRel.ValidityIntroSigmaPair (its section PairRed), which this
    file re-exports; SigValidU, fstValid, sndValid, pairCongValid and
    sigEtaValid, headline theorems, are restated here and proved by the
    library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Escape.
From Loquat.LibLogRel Require Import ValidityIntroUniverse.
From Loquat.LibLogRel Require Export ValidityIntroSigma ValidityIntroSigmaPair.

Set Universe Polymorphism.

Lemma SigValidU `{GenericTypingProperties} {Γ Γ' F F' G G'} {VΓ : [||-v Γ ≅ Γ']}
    {VF : [ Γ ||-v< one > F ≅ F' | VΓ ]}
    {VU : [ Γ ,, F ||-v< one > U | validSnoc VΓ VF ]}
    (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | UValid VΓ ])
    (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | validSnoc VΓ VF | VU ]) :
    [ Γ ||-v< one > tSig F G ≅ tSig F' G' : U | VΓ | UValid VΓ ].
Proof. exact (ValidityIntroSigma.SigValidU VFU VGU). Qed.

Lemma fstValid `{GenericTypingProperties} {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF])
    {p p'} (Vp : [Γ ||-v<l> p ≅ p' : _ | VΓ | SigValid VΓ VF VG]) :
    [Γ ||-v<l> tFst p ≅ tFst p' : _ | VΓ | VF].
Proof. exact (ValidityIntroSigma.fstValid VΓ VF VG Vp). Defined. (* data: a witness in Type, the library's, which sndValid's statement names *)

Lemma sndValid `{GenericTypingProperties} {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF])
    {p p'} (Vp : [Γ ||-v<l> p ≅ p' : _ | VΓ | SigValid VΓ VF VG])
    (VGfst := substS VG (ValidityIntroSigma.fstValid VΓ VF VG Vp)) :
    [Γ ||-v<l> tSnd p ≅ tSnd p' : _ | VΓ | VGfst].
Proof. exact (ValidityIntroSigma.sndValid VΓ VF VG Vp). Qed.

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
