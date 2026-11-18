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
    library's. Last, escape, after LogRel-Coq's
    theories/LogicalRelation/Escape.v at the same commit: reducible
    types and terms are well typed, and reducibly equal ones are
    convertible; the lemmas and the tactic escape come from
    LibLogRel.LogRelEscape, and escapeTm, a headline theorem, is
    restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.LibLogRel Require Export LogRelEscape LogRelInversion LogRelNormalRed.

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
