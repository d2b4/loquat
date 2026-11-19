(** Validity of the natural numbers, of zero and successor, and of
    the recursor with its computation rules, and of the empty type and
    of its eliminator; then of the rules for Σ types: the type former
    and its congruence, at a type level and in the universe, the
    projections, the projections of a pair computing to its components,
    pairs and their congruence, and η for Σ types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Introductions/Nat.v and Empty.v (the first part)
    and theories/Validity/Introductions/Sigma.v (the rest) at commit
    9ca549d. The lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroNat, LibLogRel.ValidityIntroEmpty,
    LibLogRel.ValidityIntroSigma (up to section ProjRed) and
    LibLogRel.ValidityIntroSigmaPair (its section PairRed), which this
    file re-exports; natElimValid, natElimSuccValid, emptyElimValid,
    SigValidU, fstValid, sndValid, pairCongValid and sigEtaValid,
    headline theorems, are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Escape.
From Loquat.LibLogRel Require Import ValidityIntroUniverse.
From Loquat.LibLogRel Require Export ValidityIntroNat ValidityIntroEmpty.
From Loquat.LibLogRel Require Export ValidityIntroSigma ValidityIntroSigmaPair.

Set Universe Polymorphism.

(** * The natural numbers and the empty type *)

Lemma natElimValid `{GenericTypingProperties} {Γ Γ' l P hz hz' hs hs' n n'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, tNat ||-v<l> P | VΓN])
    (VPz := substS VP (zeroValid VΓ))
    (Vhz : [Γ ||-v<l> hz ≅ hz' : P[tZero..] | VΓ | VPz])
    (Vhs : [Γ ||-v<l> hs ≅ hs' : _ | VΓ | elimSuccHypTyValid VΓ VP])
    (Vn : [Γ ||-v<l> n ≅ n' : _ | VΓ | VN])
    (VPn := substS VP Vn):
    [Γ ||-v<l> tNatElim P hz hs n : _ | VΓ | VPn].
Proof. exact (ValidityIntroNat.natElimValid VΓ VP Vhz Vhs Vn). Qed.

Lemma natElimSuccValid `{GenericTypingProperties} {Γ Γ' l P P' hz hz' hs hs' n}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, tNat ||-v<l> P ≅ P' | VΓN ])
    (VPz := substS VP (zeroValid VΓ))
    (Vhz : [Γ ||-v<l> hz ≅ hz' : P[tZero..] | VΓ | VPz])
    (Vhs : [Γ ||-v<l> hs ≅ hs' : _ | VΓ | elimSuccHypTyValid VΓ VP])
    (Vn : [Γ ||-v<l> n : tNat | VΓ | VN])
    (VPSn := substS VP (succValid _ Vn)) :
    [Γ ||-v<l> tNatElim P hz hs (tSucc n) ≅ tApp (tApp hs n) (tNatElim P hz hs n) : _ | VΓ | VPSn].
Proof. exact (ValidityIntroNat.natElimSuccValid VΓ VP Vhz Vhs Vn). Qed.

(** The empty type, after LogRel-Coq's
    theories/Validity/Introductions/Empty.v. *)

Lemma emptyElimValid `{GenericTypingProperties} {Γ l P n n'}
    (VΓ : [||-v Γ])
    (VN := emptyValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, tEmpty ||-v<l> P | VΓN])
    (Vn : [Γ ||-v<l> n ≅ n' : _ | VΓ | VN])
    (VPn := substS VP Vn):
    [Γ ||-v<l> tEmptyElim P n : _ | VΓ | VPn].
Proof. exact (ValidityIntroEmpty.emptyElimValid VΓ VP Vn). Qed.

(** * Σ types *)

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
