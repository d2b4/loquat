(** Reducibility of Π types of D2 from a reducible
    domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Pi.v at commit 9ca549d.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Introductions.Poly.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Poly.

Set Universe Polymorphism.

Section PolyRedPi.
  Context `{GenericTypingProperties}.

  Lemma LRPiPoly0 {Γ l A A' B B'} (wfΓ : [|- Γ]) (PAB : PolyRed Γ l A A' B B') : [Γ ||-Π<l> tProd A B ≅ tProd A' B'].
  Proof.
    eapply mkParamRedTy; tea; intros; gtyping.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition LRPiPoly {Γ l A A' B B'} (wfΓ : [|- Γ]) (PAB : PolyRed Γ l A A' B B') :
    [Γ ||-<l> tProd A B ≅ tProd A' B'] :=
    LRPi' (LRPiPoly0 wfΓ PAB).

End PolyRedPi.
