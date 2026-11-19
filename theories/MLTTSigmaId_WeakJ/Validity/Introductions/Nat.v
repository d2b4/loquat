(** Validity of the natural numbers of D2-W, of zero and
    successor, and of the recursor with its computation rules; then
    validity of the empty type and of its eliminator.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Introductions/Nat.v and Empty.v at commit 9ca549d.
    The lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroNat and LibLogRel.ValidityIntroEmpty, which
    this file re-exports; natElimValid, natElimSuccValid and
    emptyElimValid, headline theorems, are restated here and proved by
    the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Escape.
From Loquat.LibLogRel Require Export ValidityIntroNat ValidityIntroEmpty.

Set Universe Polymorphism.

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
