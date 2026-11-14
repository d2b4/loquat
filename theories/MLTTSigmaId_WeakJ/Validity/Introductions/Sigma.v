(** Validity of the rules for Σ types: the type former and its
    congruence, at a type level and in the universe, and the
    projections.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d, up to
    section ProjRed; the rest of that file is in
    MLTTSigmaId_WeakJ.Validity.Introductions.SigmaPair. The lemmas are generic over
    the terms and come from LibLogRel.ValidityIntroSigma, which this
    file re-exports; SigValidU, fstValid and sndValid, headline
    theorems, are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe.
From Loquat.LibLogRel Require Export ValidityIntroSigma.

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

Lemma subst_fst {t σ} : tFst t[σ] = (tFst t)[σ].
Proof. reflexivity. Qed.

Lemma sndValid `{GenericTypingProperties} {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF])
    {p p'} (Vp : [Γ ||-v<l> p ≅ p' : _ | VΓ | SigValid VΓ VF VG])
    (VGfst := substS VG (ValidityIntroSigma.fstValid VΓ VF VG Vp)) :
    [Γ ||-v<l> tSnd p ≅ tSnd p' : _ | VΓ | VGfst].
Proof. exact (ValidityIntroSigma.sndValid VΓ VF VG Vp). Qed.
