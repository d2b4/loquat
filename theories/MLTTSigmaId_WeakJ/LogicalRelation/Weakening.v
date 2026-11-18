(** Stability of the logical relation of D2-W under weakening: a
    reducible type stays reducible in every larger context, and so do
    its reducible terms; first one type former at a time, through the
    record [kripke] packing the weakenings of a witness.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelWeakeningLemmas, LibLogRel.LogRelWeakeningLemmasSigId
    and LibLogRel.LogRelWeakening, which this file re-exports; wkLRΣ
    and wkLR, headline theorems, are stated here for this system's
    logical relation.
    Then the instantiation of the Kripke-style quantifications of the
    relation, at the identity weakening, at the last variable and at a
    reducible argument, after LogRel-Coq's
    theories/LogicalRelation/InstKripke.v at the same commit. The lemmas,
    and instKripke of theories/LogicalRelation/Definition/Helper.v, are
    generic over the terms and come from LibLogRel.LogRelInstKripke, also
    re-exported; instKripkeSubstTm, a headline theorem, is restated here
    and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Transitivity.
From Loquat.LibLogRel Require Export LogRelWeakeningLemmas
  LogRelWeakeningLemmasSigId LogRelWeakening LogRelInstKripke.

Set Universe Polymorphism.

Lemma wkLRΣ `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) :
  kripke (LRSig' ΣA).
Proof. exact (LogRelWeakeningLemmasSigId.wkLRΣ ΣA). Qed.

Theorem wkLR@{i j k l} `{GenericTypingProperties} {l} : wkStmt@{i j k l} l.
Proof. exact LogRelWeakening.wkLR. Qed.

(** * Instantiation of Kripke-style quantifications *)

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelInstKripke, which this file re-exports;
    instKripkeSubstTm, a headline theorem, is stated here for this
    system's logical relation. *)

Theorem instKripkeSubstTm `{GenericTypingProperties} {Γ A A' B B' u u' l}
  {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
  {hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
    [Δ ||-<l> B[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel]]}
  (eq : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
    [hB Δ a b ρ wfΔ hab | Δ ||- u[a .: ρ >> tRel] ≅ u'[b .: ρ >> tRel] : _])
  (RA : [Γ ||-<l> A ≅ A'])
  [t t' ]
  (ht : [_ ||-<l> t ≅ t' : _ | RA])
  : [ _ ||-<l> u[t..] ≅ u'[t'..] : _ | instKripkeSubst hB RA ht].
Proof. exact (LogRelInstKripke.instKripkeSubstTm eq RA ht). Qed.
