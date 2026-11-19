(** Inversion of the logical relation of D2-W by the weak-head
    normal form of a type, and the weak-head reducts of reducible types
    and terms: the instance of TypeHeadLaws for this system, and the
    library's inversions, re-exported.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Induction.v at commit 9ca549d, its
    inversion principles. The inversion by the head of a weak-head
    normal type, invLRTyEqL, invLREqL, invLREqL_whred and
    invLREqL_whred', is generic over the terms and comes from
    LibLogRel.LogRelInversion, which this file re-exports with the
    instance of TypeHeadLaws that reads the head off this system's
    isType; the instances whredTyLR and whredTmLR and the lemma
    whredL_conv come from LibLogRel.LogRelEscape, also re-exported. The
    inversions at a type former, invLRU, invLRΠ, invLRΣ and
    invLRId, also come from LibLogRel.LogRelInversion.
    Then normalized witnesses of reducibility, after LogRel-Coq's
    theories/LogicalRelation/NormalRed.v at the same commit: a reducible
    type already in weak-head normal form has a witness whose reducts are
    the type itself. The definitions are generic over the terms and come
    from LibLogRel.LogRelNormalRed, also re-exported; normRedΣ and
    normRedId, headline theorems, are restated here and defined by the
    library's. Then escape, after LogRel-Coq's
    theories/LogicalRelation/Escape.v at the same commit: reducible
    types and terms are well typed, and reducibly equal ones are
    convertible; the lemmas and the tactic escape come from
    LibLogRel.LogRelEscape, and escapeTm, a headline theorem, is
    restated here and proved by the library's. Last, irrelevance, after
    LogRel-Coq's theories/LogicalRelation/Irrelevance.v at the same
    commit: two witnesses that a type is reducible, at any levels,
    relate the same terms, first at Σ types and identity types given
    irrelevance at their components; and reducibility is cumulative in
    the universe levels of Rocq. The lemmas come from
    LibLogRel.LogRelIrrelevanceSigId and LibLogRel.LogRelIrrelevance,
    also re-exported; irrΣ, irrId, irrLR and cumLR, headline theorems,
    are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.LibLogRel Require Export LogRelEscape LogRelInversion LogRelNormalRed
  LogRelIrrelevanceSigId LogRelIrrelevance.

Set Universe Polymorphism.

(** ** The head of a weak-head normal type *)

Definition tyHeadOf_term {A} (w : isType A) : TypeHead term :=
  match w with
  | UnivType => HeadU
  | @ProdType dom cod => HeadProd dom cod
  | NatType => HeadNat
  | EmptyType => HeadEmpty
  | @SigType dom cod => HeadSig dom cod
  | @IdType ty lhs rhs => HeadId ty lhs rhs
  | @NeType A _ => HeadNe A
  end.

#[export] Instance TypeHeadLaws_term : TypeHeadLaws isType whne.
Proof.
  unshelve econstructor; [exact @tyHeadOf_term | ..].
  - intros w; now rewrite (isType_uniq w UnivType).
  - intros ?? w; now rewrite (isType_uniq w ProdType).
  - intros w; now rewrite (isType_uniq w NatType).
  - intros w; now rewrite (isType_uniq w EmptyType).
  - intros ?? w; now rewrite (isType_uniq w SigType).
  - intros ??? w; now rewrite (isType_uniq w IdType).
  - intros ? ne w; now rewrite (isType_uniq w (NeType ne)).
Defined. (* data: a witness in Set; matches and projections on it reduce *)

(** ** Normalized witnesses *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelNormalRed, which this file re-exports; normRedΣ and
    normRedId, headline theorems, are stated here for this system's
    logical relation. *)

Definition normRedΣ `{GenericTypingProperties} {Γ F F' G G' l}
  (h : [Γ ||-<l> tSig F G ≅ tSig F' G']) : [Γ ||-Σ<l> tSig F G ≅ tSig F' G'] :=
  LogRelNormalRed.normRedΣ h.

Definition normRedId `{GenericTypingProperties} {Γ A A' x x' y y' l}
  (h : [Γ ||-<l> tId A x y ≅ tId A' x' y']) : [Γ ||-Id<l> tId A x y ≅ tId A' x' y'] :=
  LogRelNormalRed.normRedId h.

(** ** Escape *)

(** Escape is generic over the terms and comes from
    LibLogRel.LogRelEscape, which this file re-exports with the tactic
    escape; escapeTm, a headline theorem, is stated here for this
    system's logical relation. *)

Lemma escapeTm `{GenericTypingProperties} {l Γ A B t u} (lr : [Γ ||-< l > A ≅ B]) :
  [Γ ||-< l > t ≅ u : A | lr ] ->
  [Γ |- t : A] × [Γ |- u : A] × [Γ |- t ≅ u : A].
Proof. apply LogRelEscape.escapeTm. Qed.

(** ** Irrelevance *)

Section IrrelevanceSigId.
  Context `{GenericTypingProperties}.

  Universe v.
  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Universe i j k l i' j' k' l'.

  (** The unfolded form of [Irrelevance.irr]. *)
  Let irr {Γ l1 l2 A B1 B2} (RA1 : [Γ ||-<l1> A ≅ B1]) (RA2 : [Γ ||-<l2> A ≅ B2]) :=
    forall t u, [LogRel@{i j k l} l1 | Γ ||- t ≅ u : _ | RA1] <≈> [LogRel@{i' j' k' l'} l2 | Γ ||- t ≅ u : _ | RA2].

  Lemma irrΣ {l1 l2 Γ A B1 B2} (ΣA: [Γ ||-Σ< l1 > A ≅ B1]) (ΣA': [Γ ||-Σ< l2 > A ≅ B2])
    (ihdom: forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) B2 (R2 : [Δ ||-< l2 > (ParamRedTy.domL ΣA)⟨ρ⟩ ≅ B2]), irr (PolyRed.shpRed ΣA ρ h) R2)
    (ihcod: forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]) B2
      (R2 : [Δ ||-< l2 > (ParamRedTy.codL ΣA)[a .: ρ >> tRel] ≅ B2]), irr (PolyRed.posRed ΣA ρ h ha) R2)
    (eqdom: ParamRedTy.domL ΣA' = ParamRedTy.domL ΣA)
    (eqcod: ParamRedTy.codL ΣA' = ParamRedTy.codL ΣA) :
    irr (LRSig' ΣA) (LRSig' ΣA').
  Proof. exact (LogRelIrrelevanceSigId.irrΣ ΣA ΣA' ihdom ihcod eqdom eqcod). Qed.

  Lemma irrId {l1 l2 Γ A B1 B2} (IA: [Γ ||-Id< l1 > A ≅ B1]) (IA': [Γ ||-Id< l2 > A ≅ B2])
    (ih: forall B2 (R2 : [Γ ||-< l2 > IdRedTy.tyL IA ≅ B2]), irr (IdRedTy.tyRed IA) R2)
    (eqty: IdRedTy.tyL IA' = IdRedTy.tyL IA)
    (eqlhs: IdRedTy.lhsL IA' = IdRedTy.lhsL IA)
    (eqrhs: IdRedTy.rhsL IA' = IdRedTy.rhsL IA) :
    irr (LRId' IA) (LRId' IA').
  Proof. exact (LogRelIrrelevanceSigId.irrId IA IA' ih eqty eqlhs eqrhs). Qed.

End IrrelevanceSigId.

(** We show a general version of irrelevance, saying that the relation associated to
  two witnesses of reducibility of A (Γ ||-<l1> A ≅ B1 and Γ ||-<l2> A ≅ B2) coincide. *)
(** Interestingly, we also show irrelevance with respect to universe levels, which is crucial
in later parts of the development, where this avoids creating spurious constraints on universe levels.*)

Theorem irrLR@{i j k l i' j' k' l' v} `{GenericTypingProperties} {l1 l2}
  {Γ A B1 B2} (R1 : [Γ ||-<l1> A ≅ B1]) (R2 : [Γ ||-<l2> A ≅ B2]) :
    irr@{v i j k l i' j' k' l'} R1 R2.
Proof. exact (LogRelIrrelevance.irrLR R1 R2). Qed.

Theorem cumLR@{i j k l i' j' k' l'} `{GenericTypingProperties} {lA}
  {Γ A B} (lr : [ LogRel@{i j k l} lA | Γ ||- A ≅ B ]) :
  [ LogRel@{i' j' k' l'} lA | Γ ||- A ≅ B ].
Proof. exact (LogRelIrrelevance.cumLR lr). Qed.
