(** Symmetry of the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    the record [sym] packing a witness that B is reducible as A is, which
    relates the same terms in the other order; its proofs for Π and Σ
    types, neutral types, natural numbers and identity types; and
    symmetry of the whole relation. Each system's
    LogicalRelation/SymmetryLemmas.v and LogicalRelation/Symmetry.v
    re-export this file and keep symLRΣ, symLRId and symLR, headline
    theorems, proved by the lemmas of the same names here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d. Moved here
    from the copies of SymmetryLemmas.v and Symmetry.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution (LibLogRel.TermFormers).

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties
    and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    the logical relation of LibLogRel.LogRelPrelude to
    LibLogRel.LogRelInduction, LibLogRel.LogRelWhRedTy,
    LibLogRel.LogRelWhRedTyHelper, LibLogRel.LogRelWhRedTm,
    LibLogRel.LogRelWhRedTmHelper, LibLogRel.LogRelEscape,
    LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WeakeningSubstLemmas,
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
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

Import UnscopedNotations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.

(** The record [sym]: a witness that B is reducible as A is, relating
    the same terms in the other order. It takes only the judgments of the
    relation, so that its universe instance is that of the relation and
    of v; the lemmas below name that instance. *)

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

  Universe i j k l v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Record sym {Γ l A B} {R : [LogRel@{i j k l} l | Γ ||- A ≅ B]} :=
    { symRed : [LogRel@{i j k l} l | Γ ||- B ≅ A] ;
      symRedTm : forall {t u}, [Γ ||-<l> t ≅ u : _ | symRed] <≈> [Γ ||-<l> u ≅ t : _ | R] }.

End Defs.

Arguments sym {term RenT SubstT VarT U isType Prod Lam App Nat Zero Succ Empty
  Sig Pair Fst Snd Id Refl ta WfContext0 WfType0 Typing0 ConvType0 ConvTerm0
  ConvNeuConv0 RedType0 RedTerm0 Γ l A B} R.

Section Symmetry.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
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
    `{!WfTypeBaseProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (U := U) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}.

  (** Instance resolution does not find symmetry of conversion at a
      type that is a term former, such as U or Nat, whose type is a
      class of LibLogRel.TermFormers, so it is given directly. *)
  #[local] Hint Extern 1 (Symmetric (conv_neu_ty _ _)) =>
    exact (PER_Symmetric (PER := convneu_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Symmetric (conv_term _ _)) =>
    exact (PER_Symmetric (PER := convtm_equiv)) : typeclass_instances.

  Section SymLemmas.

  Universe i j k l v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Definition symPoly {Γ l A A' B B'} (ΠA : PolyRed Γ l A A' B B')
    (ihdom: forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΠA ρ h))
    (ihcod: forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
      (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΠA ρ h ha))
      : PolyRed Γ l A' A B' B.
  Proof.
    unshelve econstructor.
    * intros; now unshelve eapply symRed, ihdom.
    * intros; (unshelve eapply symRed, ihcod); tea.
      now eapply symRedTm.
  Defined.

  Definition symParamRedTy {T Γ l A A'} (ΠA : ParamRedTy T Γ l A A')
    (ihdom: forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΠA ρ h))
    (ihcod: forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
      (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΠA ρ h ha))
      : ParamRedTy T Γ l A' A.
  Proof.
    destruct ΠA; cbn in *; unshelve econstructor.
    5,6: eassumption.
    1,2: now symmetry.
    now eapply symPoly.
  Defined.

  Section SymΠ.
    Context {Γ l A A'} (ΠA : [Γ ||-Π<l> A ≅ A'])
      (ihdom: forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΠA ρ h))
      (ihcod: forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΠA ρ h ha)).

    Let symΠ := symParamRedTy ΠA ihdom ihcod.

    Definition symIsLRFun {t} : isLRFun (Lam := Lam) ΠA t <≈> isLRFun (Lam := Lam) symΠ t.
    Proof.
      split.
      - intros [???? Rbody|].
        * constructor; tea.
          1: etransitivity; tea; eapply ParamRedTy.eqdom.
          intros; eapply ihcod, Rbody.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
      - intros [???? Rbody|].
        * constructor; tea.
          1: etransitivity; tea; eapply ParamRedTy.eqdom.
          intros ? a b ρ h ha.
          unshelve eapply ihcod, irrLR, Rbody; tea.
          now eapply ihdom.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
    Qed.

    Definition symPiRedTm {t} : PiRedTm (Lam := Lam) ΠA t <≈> PiRedTm (Lam := Lam) symΠ t.
    Proof.
      split; intros [?? ?%symIsLRFun]; econstructor; tea.
      all: eapply redtmwf_conv; tea; apply ParamRedTy.eq.
    Defined.

    Definition symPiRedTmEq {t u} : PiRedTmEq (Lam := Lam) (App := App) ΠA t u <≈> PiRedTmEq (Lam := Lam) (App := App) symΠ u t.
    Proof.
      split; intros []; unshelve econstructor; try now eapply symPiRedTm.
      1,3: cbn; eapply convtm_conv; [now symmetry| eapply ParamRedTy.eq].
      all: cbn; intros; unshelve eapply ihcod, irrLR, eqApp; tea; now eapply ihdom.
    Qed.

    Definition symLRΠ : sym@{i j k l v} (LRPi' ΠA).
    Proof. exists (LRPi' symΠ); intros; cbn; split; eapply symPiRedTmEq. Qed.
  End SymΠ.


  Lemma symNe {Γ A B} : neRedTy (term := term) (U := U) Γ A B ->
    neRedTy (term := term) (U := U) Γ B A.
  Proof.
    intros []; unshelve econstructor.
    3,4: tea.
    now symmetry.
  Defined.

  Lemma symNeNf {Γ t u A} : NeNf.RedTmEq Γ A t u -> NeNf.RedTmEq Γ A u t.
  Proof.
    intros []; econstructor; tea; now symmetry.
  Qed.

  Lemma symNatRedTmEq {Γ} :
    (forall t u, NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
      NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ u t) ×
    (forall t u, NatRedTmEq.NatPropEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
      NatRedTmEq.NatPropEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ u t).
  Proof.
    unshelve epose proof (h := NatRedTmEq._NatRedEqInduction (term := term)
      (Nat := Nat) (Zero := Zero) (Succ := Succ) (Γ := Γ)
      (fun t u _ => NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat)
        (Zero := Zero) (Succ := Succ) Γ u t)
      (fun t u _ => NatRedTmEq.NatPropEq (term := term) (Nat := Nat)
        (Zero := Zero) (Succ := Succ) Γ u t) _ _ _ _); cbn.
    - intros; econstructor; tea; now symmetry.
    - constructor.
    - intros; now constructor.
    - intros; constructor; now eapply symNeNf.
    - destruct h as [h1 h2]; split; intros ??; [eapply h1|eapply h2].
  Qed.


  Section SymΣ.
    Context {Γ l A A'} (ΣA : [Γ ||-Σ<l> A ≅ A'])
      (ihdom: forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΣA ρ h))
      (ihcod: forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΣA ρ h ha)).

    Let symΣ := symParamRedTy ΣA ihdom ihcod.

    Definition symIsLRPair {t} : isLRPair (Pair := Pair) ΣA t <≈> isLRPair (Pair := Pair) symΣ t.
    Proof.
      split.
      - intros [???????? r1 r2|].
        * unshelve eapply PairLRPair; tea.
          2: etransitivity; tea; eapply ParamRedTy.eqdom.
          + intros; now eapply ihdom.
          + etransitivity; tea; erewrite 2!eq_subst_scons.
            symmetry; eapply escapeEq.
            unshelve eapply PolyRed.posRed, r1; gtyping.
          + intros; (unshelve now eapply ihcod, irrLR); tea.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
      - intros [???????? r1 r2|].
        * unshelve eapply PairLRPair; tea.
          2: etransitivity; tea; eapply ParamRedTy.eqdom.
          + intros; now eapply ihdom.
          + etransitivity; tea; erewrite 2!eq_subst_scons.
            symmetry; eapply escapeEq.
            unshelve eapply PolyRed.posRed, r1; gtyping.
          + intros; (unshelve now eapply ihcod, irrLR); tea.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
    Qed.

    Definition symSigRedTm {t} : SigRedTm (Pair := Pair) ΣA t <≈> SigRedTm (Pair := Pair) symΣ t.
    Proof.
      split; intros [?? ?%symIsLRPair]; econstructor; tea.
      all: eapply redtmwf_conv; tea; apply ParamRedTy.eq.
    Defined.

    Definition symSigRedTmEq {t u} : SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd) ΣA t u <≈> SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd) symΣ u t.
    Proof.
      split; intros []; unshelve econstructor; try now eapply symSigRedTm.
      3,5: cbn; eapply convtm_conv; [now symmetry| eapply ParamRedTy.eq].
      1,2: cbn; intros; now eapply ihdom.
      all: cbn; intros; unshelve (now eapply ihcod, irrLR); tea.
    Qed.

    Definition symLRΣ : sym@{i j k l v} (LRSig' ΣA).
    Proof. exists (LRSig' symΣ); intros; cbn; split; eapply symSigRedTmEq. Qed.
  End SymΣ.

  Section SymId.
  Context {Γ l A B} (IA: [Γ ||-Id< l > A ≅ B]) (ihdom:  sym@{i j k l v} (IdRedTy.tyRed IA)).

  Lemma symId : [Γ ||-Id<l> B ≅ A].
  Proof.
    destruct IA; unshelve econstructor.
    8,9: tea.
    * now eapply ihdom.
    * now symmetry.
    * now eapply ihdom.
    * now eapply ihdom.
    * constructor.
      1: intros ?? ?%ihdom; eapply ihdom; cbn in *; now symmetry.
      intros ??? ?%ihdom ?%ihdom; eapply ihdom; cbn in *; now etransitivity.
  Defined.

  #[local] Instance : PER _ := IA.(IdRedTy.tyPER).
  #[local] Instance : PER _ := symId.(IdRedTy.tyPER).

  Lemma symIdPropEq {t u} : IdPropEq IA t u <≈> IdPropEq symId u t.
  Proof.
    pose proof (escapeEq (IA.(IdRedTy.tyRed))).
    split; intros []; constructor; tea.
    - etransitivity; tea; now symmetry.
    - etransitivity; tea; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.lhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.lhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.rhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.rhsRed]; now symmetry.
    - eapply symNeNf, NeNf.conv_; tea; eapply IdRedTy.eq.
    - etransitivity; tea.
    - etransitivity; tea.
    - eapply ihdom; etransitivity; [|apply symId.(IdRedTy.lhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.lhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.rhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.rhsRed)]; now symmetry.
    - eapply symNeNf, NeNf.conv_; tea; eapply IdRedTy.eq.
  Qed.

  Lemma symIdRedTmEq {t u} : IdRedTmEq IA t u <≈> IdRedTmEq symId u t.
  Proof.
    split; intros [????? ?%symIdPropEq]; econstructor; tea.
    3,6: eapply convtm_conv; [now symmetry|]; eapply IdRedTy.eq.
    all: eapply redtmwf_conv; tea; eapply IdRedTy.eq.
  Qed.

  Lemma symLRId : sym@{i j k l v} (LRId' IA).
  Proof.
    exists (LRId' symId).
    intros; split; eapply symIdRedTmEq.
  Qed.

  End SymId.

  End SymLemmas.

  Theorem symLR_rec@{h i j k l v} {l}
    (ih : forall l', l' << l -> forall {Γ A B} (R : [Γ ||-<l'> A ≅ B]), sym@{h i j k v} R)
    {Γ A B} (R : [Γ ||-<l> A ≅ B]) : sym@{i j k l v} R.
  Proof.
    revert ih; indLR R.
    - intros h ih; unshelve econstructor.
      + destruct h; apply LRU_; now unshelve econstructor.
      + cbn; intros ??; split; intros []; cbn in *.
        all: unshelve econstructor; tea;[now symmetry|]; cbn.
        1,2: eapply redTyRecBwd.
        1,2: unshelve eapply symRed, ih, URedTy.lt.
        1,2: now eapply redTyRecFwd.
    - intros h _ ; unshelve econstructor.
      1: now eapply LRne_, symNe.
      + pose proof (convty_term (convtm_convneu (isPosType_U (isType := isType) (isPosType := isPosType) (whne := whne)) (neRedTy.eq h))).
        cbn; intros ??; split; intros []; cbn in *.
        all: unshelve econstructor; cbn.
        5,6,8,9: eapply redtmwf_conv;tea; now symmetry.
        1,2: eapply convneu_conv; [now symmetry|]; tea; now symmetry.
    - intros ΠA ihdom ihcod ih.
      eapply symLRΠ.
      all: intros; eauto.
    - intros NA _; unshelve econstructor.
      + eapply LRNat_; destruct NA; now econstructor.
      + intros; cbn; split; eapply symNatRedTmEq.
    - intros EA _; unshelve econstructor.
      + eapply LREmpty_; destruct EA; now econstructor.
      + intro; cbn; split; intros []; econstructor; tea; now eapply symNeNf.
    - intros ΣA ihdom ihcod ih; eapply symLRΣ; intros; eauto.
    - intros IA ihdom ih; eapply symLRId; eauto.
  Qed.


  Theorem symLR0@{i j k l v} : forall {Γ A B} (R : [Γ ||-<zero> A ≅ B]), sym@{i j k l v} R.
  Proof.
    eapply symLR_rec; intros ? h; inversion h.
  Qed.

  Theorem symLR@{h i j k l v} : forall {l Γ  A B} (R : [Γ ||-<l> A ≅ B]), sym@{i j k l v} R.
  Proof.
    intros []; [intros; eapply symLR0| apply symLR_rec].
    intros ? h; inversion h; intros; eapply symLR0.
  Qed.
End Symmetry.
