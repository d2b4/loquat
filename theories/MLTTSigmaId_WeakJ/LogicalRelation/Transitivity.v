(** Transitivity of the logical relation of D2-W: reducible
    equality of types composes, and the composite witness relates the
    composite of related terms; first one type former at a time, for
    neutral, Π, Σ and identity types, through the record [trans]; then
    its consequences: reducibility of types and of terms are partial
    equivalence relations. Then reflection: well-typed neutral terms
    related by neutral conversion are reducibly equal at every
    reducible type; and closure under weak-head expansion of types and
    terms, with its converse for weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v, Neutral.v and Reduction.v
    at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId,
    LibLogRel.LogRelTransitivity and
    LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelNeutralLemmas, LibLogRel.LogRelNeutral,
    LibLogRel.LogRelReductionLemmas and LibLogRel.LogRelReduction,
    which this file re-exports; transLRΣ, transLRId, transLR, perLRTm,
    reflect_Sig, reflect_Id, reflectLR, redSubstTmEq and redTmFwd',
    headline theorems, are restated here and proved by the library's,
    and the instances are stated here for this system's logical
    relation.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import PackedPER.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion.
From Loquat.LibLogRel Require Export LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences LogRelNeutralLemmas LogRelNeutral
  LogRelReductionLemmas LogRelReduction.

Set Universe Polymorphism.

Section TransitivitySigId.
  Context `{GenericTypingProperties}.
  Context {Γ : context} {l1 l2 : TypeLevel} {A B C : term}.

  Section transΣ.
    Context (ΣAB : [Γ ||-Σ<l1> A ≅ B]) (ΣBC : [Γ ||-Σ<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΣAB)⟨ρ⟩ ≅ C]),
        trans (PolyRed.shpRed ΣAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΣAB ρ h | Δ ||- a ≅ b: _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΣAB) [b .: ρ >> tRel] ≅ C]),
        trans (PolyRed.posRed ΣAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΣBC = ParamRedTy.domR ΣAB)
      (eqcod : ParamRedTy.codL ΣBC = ParamRedTy.codR ΣAB).

    Definition transLRΣ : trans (LRSig' ΣAB) (LRSig' ΣBC).
    Proof. exact (LogRelTransitivityLemmasSigId.transLRΣ ΣAB ΣBC ihdom ihcod eqdom eqcod). Qed.

  End transΣ.

  Section transId.
  Context (IAB : [Γ ||-Id<l1> A ≅ B]) (IBC : [Γ ||-Id<l2> B ≅ C])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > IdRedTy.tyR IAB ≅ C]), trans (IdRedTy.tyRed IAB) RBC)
    (* (ihkr: forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (IdRedTy.tyR IAB)⟨ρ⟩ ≅ C]),
      trans (IdRedTy.tyKripke IAB ρ wfΔ) RBC) *)
    ( eqty: IdRedTy.tyL IBC = IdRedTy.tyR IAB )
    ( eqlhs: IdRedTy.lhsL IBC = IdRedTy.lhsR IAB )
    ( eqrhs: IdRedTy.rhsL IBC = IdRedTy.rhsR IAB ).

  Definition transLRId : trans (LRId' IAB) (LRId' IBC).
  Proof. exact (LogRelTransitivityLemmasSigId.transLRId IAB IBC ihty eqty eqlhs eqrhs). Qed.

  End transId.

End TransitivitySigId.

Theorem transLR@{h i j k l h' i' j' k' l' v} `{GenericTypingProperties} {Γ l1 l2 A B C}
  (RAB : [Γ ||-<l1> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]) :
  trans@{i j k l i' j' k' l' v} RAB RBC.
Proof. exact (LogRelTransitivity.transLR RAB RBC). Qed.

(** ** Consequences: partial equivalence relations *)

(** The library's lemmas need the laws of the heads of types, so the
    files that use them get the instance from here. *)
#[export] Existing Instance TypeHeadLaws_term.

Instance perLRTy `{GenericTypingProperties} {Γ l} : PER (LRAdequate Γ (LogRel l)).
Proof. exact LogRelTransitivityConsequences.perLRTy. Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance perLRTm `{GenericTypingProperties} {Γ l A B} (RAB : [Γ ||-<l> A ≅ B]) :
  PER (RAB.(LRPack.eqTm)).
Proof. exact (LogRelTransitivityConsequences.perLRTm RAB). Qed.

Instance iperLRTm `{GenericTypingProperties} {Γ l} :
  IPER (LRAdequate Γ (LogRel l)) (fun _ => term) (fun _ _ RA => RA.(LRPack.eqTm)).
Proof. exact LogRelTransitivityConsequences.iperLRTm. Qed.

(** ** Reflection *)

Theorem reflect_Sig `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-Σ< l > A ≅ B])
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRSig' RA).
Proof. exact (LogRelNeutralLemmas.reflect_Sig RA ihdom ihcod). Qed.

Theorem reflect_Id `{GenericTypingProperties} {l Γ A B}
  (IA : [Γ ||-Id<l> A ≅ B]) : reflect (LRId' IA).
Proof. exact (LogRelNeutral.reflect_Id IA). Qed.

Theorem reflectLR `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof. exact (LogRelNeutral.reflectLR RA). Qed.

(** ** Closure under weak-head expansion *)

Lemma redSubstTmEq `{GenericTypingProperties} {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A ] ->
  [Γ |- tr ⤳* ur : A' ] ->
  [Γ ||-<l> tl ≅ tr : A | RA].
Proof. exact (LogRelReductionLemmas.redSubstTmEq RA). Qed.

Lemma redTmFwd' `{GenericTypingProperties} {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [× [Γ ||-<l> t ≅ (whredtmL Rtu).(tmred_whnf) : _| RA],
    [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA],
    [Γ ||-<l> (whredtmR Rtu).(tmred_whnf) ≅ u : _ | RA],
    [Γ ||-<l> A ≅ (whredtyL RA).(tyred_whnf)] &
    [Γ ||-<l> A ≅ (whredtyR RA).(tyred_whnf)] ].
Proof. exact (LogRelReduction.redTmFwd' Rtu). Qed.
