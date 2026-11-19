(** Symmetry and transitivity of the logical relation of D2-W.
    First symmetry: if A and B are reducibly equal then so are B and A,
    and the two witnesses relate the same terms in opposite orders; one
    type former at a time, through the record [sym] packing a symmetric
    witness, for Σ and identity types, then at every reducible type.
    Then transitivity: reducible equality of types composes, and the
    composite witness relates the composite of related terms; first one
    type former at a time, for neutral, Π, Σ and identity types, through
    the record [trans]; then
    its consequences: reducibility of types and of terms are partial
    equivalence relations. Then reflection: well-typed neutral terms
    related by neutral conversion are reducibly equal at every
    reducible type; and closure under weak-head expansion of types and
    terms, with its converse for weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Symmetry.v, Transitivity.v, Neutral.v and
    Reduction.v at commit 9ca549d. The lemmas are generic over the
    terms and come from LibLogRel.LogRelSymmetryLemmas,
    LibLogRel.LogRelSymmetrySigId, LibLogRel.LogRelSymmetry,
    LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId,
    LibLogRel.LogRelTransitivity and
    LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelNeutralLemmas, LibLogRel.LogRelNeutral,
    LibLogRel.LogRelReductionLemmas and LibLogRel.LogRelReduction,
    which this file re-exports; symLRΣ, symLRId, symLR, transLRΣ, transLRId, transLR, perLRTm,
    reflect_Sig, reflect_Id, reflectLR, redSubstTmEq and redTmFwd',
    headline theorems, are restated here and proved by the library's,
    and the instances are stated here for this system's logical
    relation. Last, stability under weakening, after LogRel-Coq's
    theories/LogicalRelation/Weakening.v at the same commit: a reducible
    type stays reducible in every larger context, and so do its
    reducible terms, first one type former at a time, through the record
    [kripke] packing the weakenings of a witness; the lemmas come from
    LibLogRel.LogRelWeakeningLemmas, LibLogRel.LogRelWeakeningLemmasSigId
    and LibLogRel.LogRelWeakening, also re-exported, and wkLRΣ and wkLR,
    headline theorems, are stated here for this system's logical
    relation. With it, the instantiation of the Kripke-style
    quantifications of the relation, at the identity weakening, at the
    last variable and at a reducible argument, after LogRel-Coq's
    theories/LogicalRelation/InstKripke.v at the same commit; the
    lemmas, and instKripke of theories/LogicalRelation/Definition/Helper.v,
    come from LibLogRel.LogRelInstKripke, also re-exported, and
    instKripkeSubstTm, a headline theorem, is restated here and proved
    by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import PackedPER.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion.
From Loquat.LibLogRel Require Export LogRelSymmetryLemmas
  LogRelSymmetrySigId LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences LogRelNeutralLemmas LogRelNeutral
  LogRelReductionLemmas LogRelReduction LogRelWeakeningLemmas
  LogRelWeakeningLemmasSigId LogRelWeakening LogRelInstKripke.

Set Universe Polymorphism.

(** ** Symmetry, one type former at a time *)

Section Symmetry.
  Context `{GenericTypingProperties}.

  Universe i j k l v.

  Section SymΣ.
    Context {Γ l A A'} (ΣA : [Γ ||-Σ<l> A ≅ A'])
      (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΣA ρ h))
      (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΣA ρ h ha)).

    Definition symLRΣ : sym@{i j k l v} (LRSig' ΣA).
    Proof. exact (LogRelSymmetrySigId.symLRΣ ΣA ihdom ihcod). Qed.
  End SymΣ.

  Section SymId.
  Context {Γ l A B} (IA: [Γ ||-Id< l > A ≅ B]) (ihdom:  sym@{i j k l v} (IdRedTy.tyRed IA)).

  Lemma symLRId : sym@{i j k l v} (LRId' IA).
  Proof. exact (LogRelSymmetrySigId.symLRId IA ihdom). Qed.

  End SymId.

End Symmetry.

(** ** Symmetry at every reducible type *)

Theorem symLR@{h i j k l v} `{GenericTypingProperties} :
  forall {l Γ  A B} (R : [Γ ||-<l> A ≅ B]), sym@{i j k l v} R.
Proof. intros l Γ A B R; exact (LogRelSymmetry.symLR R). Qed.

(** ** Transitivity, one type former at a time *)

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

(** ** Weakening *)

Lemma wkLRΣ `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) :
  kripke (LRSig' ΣA).
Proof. exact (LogRelWeakeningLemmasSigId.wkLRΣ ΣA). Qed.

Theorem wkLR@{i j k l} `{GenericTypingProperties} {l} : wkStmt@{i j k l} l.
Proof. exact LogRelWeakening.wkLR. Qed.

(** ** Instantiation of Kripke-style quantifications *)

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
