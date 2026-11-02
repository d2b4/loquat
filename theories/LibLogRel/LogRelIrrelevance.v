(** Irrelevance and cumulativity of the logical relation of the systems
    built from LogRel-Coq that have Σ and identity types, generic over
    the terms: two witnesses that a type is reducible, at any levels and
    universe instances, relate the same terms, and reducibility at one
    universe instance gives reducibility at another. Each system's
    LogicalRelation/Irrelevance.v re-exports this file and keeps irrLR
    and cumLR, headline theorems, proved by the lemmas of the same names
    here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, but its
    sections IrrΣ and IrrId, which are LibLogRel.LogRelIrrelevanceSigId.
    Moved here from the copies of Irrelevance.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers) and the
    inversion of LibLogRel.LogRelInversion.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties and
    LibLogRel.SigIdRedTermProperties, LibLogRel.SigIdGenericConsequences,
    LibLogRel.GenericDeterminism, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, .LogRelUniverse, .LogRelNe, .LogRelPoly,
    .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig, .LogRelId, .LogRelDef,
    .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.WellWeakening,
    LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws RawWeakening WellWeakening.

Import UnscopedNotations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.

(** We show a general version of irrelevance, saying that the relation associated to
  two witnesses of reducibility of A (Γ ||-<l1> A ≅ B1 and Γ ||-<l2> A ≅ B2) coincide. *)
(** Interestingly, we also show irrelevance with respect to universe levels, which is crucial
in later parts of the development, where this avoids creating spurious constraints on universe levels.*)

(** The statements of irrelevance and cumulativity. They take only the
    judgments of the relation, so that their universe instances are
    those of the relation and of v. *)

Section Defs.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Universe v.
  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Universe i j k l i' j' k' l'.

  Definition cumImpl l := forall Γ A B, [LogRel@{i j k l} l | Γ ||- A ≅ B] -> [LogRel@{i' j' k' l'} l | Γ ||- A ≅ B].
  Definition cum l := forall Γ A B, [LogRel@{i j k l} l | Γ ||- A ≅ B] <≈> [LogRel@{i' j' k' l'} l | Γ ||- A ≅ B].

  Definition irr {Γ l1 l2 A B1 B2} (RA1 : [Γ ||-<l1> A ≅ B1]) (RA2 : [Γ ||-<l2> A ≅ B2]) :=
    forall t u, [LogRel@{i j k l} l1 | Γ ||- t ≅ u : _ | RA1] <≈> [LogRel@{i' j' k' l'} l2 | Γ ||- t ≅ u : _ | RA2].

End Defs.

Section Irrelevance.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}.

  Universe v.
  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).


  Lemma irrImplU@{h i j k l h' i' j' k' l' } {l1 l2}
    (ih : forall l, l << l1 -> l << l2 -> cumImpl@{v h i j k h' i' j' k'} l)
    {Γ A B1 B2} (h : (URedTy (term := term) (U := U) l1 Γ A B1)) (h' : (URedTy (term := term) (U := U) l2 Γ A B2)) {t u} :
    [LogRel@{i j k l} l1 | _ ||- t ≅ u : _ | LRU_ h] -> [LogRel@{i' j' k' l'} l2 | _ ||- t ≅ u : _| LRU_ h'].
  Proof.
    assert (eq : h.(URedTy.level) = h'.(URedTy.level)) by now destruct h.(URedTy.lt), h'.(URedTy.lt).
    cbn ; intros [].
    eapply redTyRecFwd in relEq.
    unshelve econstructor.
    4: eapply redTyRecBwd.
    1-3: destruct h, h'; cbn in *; subst; tea; cbn.
    eapply ih ; [|eapply URedTy.lt|].
    all: rewrite <-eq; tea; eapply URedTy.lt.
  Qed.


  Universe i j k l i' j' k' l'.

  Let irr {Γ l1 l2 A B1 B2} (RA1 : [Γ ||-<l1> A ≅ B1]) (RA2 : [Γ ||-<l2> A ≅ B2]) :=
    Eval unfold irr in irr@{v i j k l i' j' k' l'} RA1 RA2.

  Lemma irrU@{h h'} {l1 l2}
    (ih : forall l, l << l1 -> l << l2 -> cum@{v h i j k h' i' j' k'} l)
    {Γ A B1 B2} (h : (URedTy (term := term) (U := U) l1 Γ A B1)) (h' : (URedTy (term := term) (U := U) l2 Γ A B2)) : irr (LRU_ h) (LRU_ h').
  Proof.
    intros ??; split; eapply irrImplU;
    intros ? lt1 lt2 ???; [apply (fst (ih _ lt1 lt2 _ _ _) ) | apply (snd (ih _ lt2 lt1 _ _ _) )].
  Qed.

  Section IrrΠ.
  Context {l1 l2 Γ A B1 B2} (ΠA: [Γ ||-Π< l1 > A ≅ B1]) (ΠA': [Γ ||-Π< l2 > A ≅ B2])
    (ihdom: forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) B2 (R2 : [Δ ||-< l2 > (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ B2]),
      irr (PolyRed.shpRed ΠA ρ h) R2)
    (ihcod: forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _ ]) B2
      (R2 : [Δ ||-< l2 > (ParamRedTy.codL ΠA)[a .: ρ >> ids] ≅ B2]), irr (PolyRed.posRed ΠA ρ h ha) R2)
    (eqdom: ParamRedTy.domL ΠA' = ParamRedTy.domL ΠA)
    (eqcod: ParamRedTy.codL ΠA' = ParamRedTy.codL ΠA).

  Lemma irrIsLRFun : forall t, isLRFun (Lam := Lam) ΠA' t <≈> isLRFun (Lam := Lam) ΠA t.
  Proof.
    destruct ΠA, ΠA'; cbn in *; subst.
    intros ? ; split ; intros [|]; constructor; tea; cbn in *.
    1,2: unshelve (intros; eapply ihcod;  apply e); tea; now eapply ihdom.
  Qed.

  Lemma irrPiRedTm0 {t} : PiRedTm (Lam := Lam) ΠA' t <≈> PiRedTm (Lam := Lam) ΠA t.
  Proof.
    split; intros [? hred]; econstructor.
    2,4: now eapply irrIsLRFun.
    all: revert hred; cbn; now rewrite eqdom, eqcod.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma irrΠ : irr (LRPi' ΠA) (LRPi' ΠA').
  Proof.
    intros ?? ; split ; intros [rL rR].
    - exists (snd irrPiRedTm0 rL) (snd irrPiRedTm0 rR); cbn.
      1: now rewrite eqdom, eqcod.
      intros; destruct ΠA, ΠA'; cbn in *; subst.
      (unshelve eapply ihcod, eqApp); tea; now eapply ihdom.
    - exists (fst irrPiRedTm0 rL) (fst irrPiRedTm0 rR); cbn.
      1: now rewrite <-eqdom, <-eqcod.
      intros; destruct ΠA, ΠA'; cbn in *; subst.
      (unshelve eapply ihcod, eqApp); tea; now eapply ihdom.
  Qed.

  End IrrΠ.

  Lemma irrLR_rec@{h h'}
    {l1 l2}
    (ih : forall l, l << l1 -> l << l2 -> cum@{v h i j k h' i' j' k'} l)
    {Γ A B1 B2} (R1 : [Γ ||-<l1> A ≅ B1]) (R2 : [Γ ||-<l2> A ≅ B2]) : irr R1 R2.
  Proof.
    pose (i := invLREqL_whred R1 R2).
    revert B2 R2 i ih; indLR R1.
    - intros h B2 R2 i ih; invLRHead i; destruct i as [h']; subst; now eapply irrU.
    - intros neA ?? i _; invLRHead i; destruct i as [neB [? eq]]; subst; intros ??; split; cbn.
      + intros []; econstructor; now rewrite eq.
      + intros [??]; econstructor; now rewrite eq in *.
    - intros ΠA ihdom ihcod ?? i ?; invLRHead i; destruct i as [ΠA' [? eqdom eqcod]]; subst; cbn in *.
      now eapply irrΠ.
    - intros NA ?? i ?; invLRHead i; destruct i as [NA' ?]; subst; intros ??; split; now cbn.
    - intros EA ?? i ?; invLRHead i; destruct i as [EA' ?]; subst; intros ??; split; now cbn.
    - intros ΣA ihdom ihcod ?? i ?; invLRHead i; destruct i as [ΣA' [? eqdom eqcod]]; subst; cbn in *.
      refine (irrΣ ΣA ΣA' _ _ eqdom eqcod); intros; [eapply ihdom|eapply ihcod]; tea.
    - intros IA ih ?? i ?; invLRHead i; destruct i as [IA' [? eqty eqlhs eqrhs]]; subst.
      refine (irrId IA IA' _ eqty eqlhs eqrhs); intros; eapply ih; tea.
  Qed.


#[local]
Lemma cumPolyRed@{h h'} {lA}
  (ih : forall l, l << lA -> cum@{v h i j k h' i' j' k'} l)
  (Γ : list term) (shp shp' pos pos' : term)
  (PA : PolyRed@{i j k l} Γ lA shp shp' pos pos')
  (IHshp : forall (Δ : list term) (ρ : Δ ≤ Γ), [ |-[ ta ] Δ] ->
    [LogRel@{i' j' k' l'} lA | Δ ||- shp⟨ρ⟩ ≅ shp'⟨ρ⟩])
  (IHpos : forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
          [PolyRed.shpRed PA ρ h | _ ||- a ≅ b : _] ->
          [LogRel@{i' j' k' l'} lA | Δ ||- pos[a .: ρ >> ids] ≅ pos'[b .: ρ >> ids]]) :
  PolyRed@{i' j' k' l'} Γ lA shp shp' pos pos'.
Proof.
  unshelve econstructor.
  + intros ; now eapply IHshp.
  + intros; cbn; unshelve eapply IHpos; tea; now eapply irrLR_rec.
Qed.


Lemma cumLR_rec@{h h'} {lA}
  (ih : forall l, l << lA -> cum@{v h i j k h' i' j' k'} l)
  {Γ A B} (lr : [ LogRel@{i j k l} lA | Γ ||- A ≅ B ]) :
  [ LogRel@{i' j' k' l'} lA | Γ ||- A ≅ B ].
Proof.
  revert ih; indLR lr.
  - intros [] ? ; eapply LRU_; now econstructor.
  - intros; now eapply LRne_.
  - intros [] IHdom IHcod ?; cbn in *.
    eapply LRPi'; econstructor.
    5: now eapply cumPolyRed.
    all: tea.
  - intros; now eapply LRNat_.
  - intros; now eapply LREmpty_.
  - intros [] IHdom IHcod ?; cbn in *.
    eapply LRSig'; econstructor.
    5: now eapply cumPolyRed.
    all: tea.
  - intros [] IHPar ?; cbn in *.
    eapply LRId'; unshelve econstructor.
    8-10: tea.
    1: now eapply IHPar.
    1,2: now apply  (irrLR_rec (fun l lt _ => ih l lt) tyRed).
    constructor.
    + intros ?? ?%(irrLR_rec (fun l lt _ => ih l lt) tyRed).
      apply (irrLR_rec (fun l lt _ => ih l lt) tyRed); now symmetry.
    + intros ??? ?%(irrLR_rec (fun l lt _ => ih l lt) tyRed) ?%(irrLR_rec (fun l lt _ => ih l lt) tyRed).
      apply (irrLR_rec (fun l lt _ => ih l lt) tyRed); now etransitivity.
Qed.

End Irrelevance.

Section IrrelevanceLR.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}.


  Lemma cumLR0@{i j k l i' j' k' l' v} :
  cum@{v i j k l i' j' k' l'} zero.
Proof.
  intros; split; eapply cumLR_rec;
  intros ? h; inversion h.
Qed.



  Lemma irrLR@{i j k l i' j' k' l' v} {l1 l2}
  {Γ A B1 B2} (R1 : [Γ ||-<l1> A ≅ B1]) (R2 : [Γ ||-<l2> A ≅ B2]) :
    irr@{v i j k l i' j' k' l'} R1 R2.
Proof.
  split; eapply irrLR_rec; intros l [] ?; exact cumLR0.
Qed.

  Lemma cumLR@{i j k l i' j' k' l'} {lA}
  {Γ A B} (lr : [ LogRel@{i j k l} lA | Γ ||- A ≅ B ]) :
  [ LogRel@{i' j' k' l'} lA | Γ ||- A ≅ B ].
Proof.
  eapply cumLR_rec; tea; intros ? []; exact cumLR0.
Qed.

End IrrelevanceLR.
