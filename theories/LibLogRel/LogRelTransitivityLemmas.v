(** Transitivity of the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms,
    one type former at a time: the record [trans] packing a witness that
    A is reducible as C is, given witnesses for A and B and for B and C,
    and its proofs for neutral types and Π types. The Σ and identity
    cases are LibLogRel.LogRelTransitivityLemmasSigId, and the whole
    relation LibLogRel.LogRelTransitivity.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    section TransitivityLemmas but its sections transΣ and transId.
    Moved here from the copies of TransitivityLemmas.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution (LibLogRel.TermFormers).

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
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetry,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.WeakeningSubstLemmas, LibLogRel.AutoSubst, Equations,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic sections below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetryLemmas LogRelSymmetry.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

Import UnscopedNotations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.

(** The record [trans]. It takes only the judgments of the relation, so
    that its universe instance is that of the two relations and of v;
    the lemmas below name that instance. *)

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

  Universe i j k l i' j' k' l' v.

  Record trans {Γ l1 l2 A B C}
   {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B]}
   {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C]}
  := {
    transRed : [LogRel@{i j k l} l1 | Γ ||- A ≅ C] ;
    transRedTm : forall t u v,
      [_ ||-<l1> t ≅ u : _ | RAB] ->
      [_ ||-<l2> u ≅ v : _ | RBC] ->
      [_ ||-<l1> t ≅ v : _ | transRed ]
  }.

End Defs.

Arguments trans {term RenT SubstT VarT U isType Prod Lam App Nat Zero Succ Empty
  Sig Pair Fst Snd Id Refl ta WfContext0 WfType0 Typing0 ConvType0 ConvTerm0
  ConvNeuConv0 RedType0 RedTerm0 Γ l1 l2 A B C} RAB RBC.

Section Transitivity.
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

  (** Instance resolution does not find symmetry and transitivity of
      conversion at a type that is a term former, such as U or Nat, whose type is a
      class of LibLogRel.TermFormers, so it is given directly. *)
  #[local] Hint Extern 1 (Symmetric (conv_neu_ty _ _)) =>
    exact (PER_Symmetric (PER := convneu_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Symmetric (conv_term _ _)) =>
    exact (PER_Symmetric (PER := convtm_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Transitive (conv_neu_ty _ _)) =>
    exact (PER_Transitive (PER := convneu_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Transitive (conv_term _ _)) =>
    exact (PER_Transitive (PER := convtm_equiv)) : typeclass_instances.

  Section TransitivityLemmas.
  Universe i j k l i' j' k' l' v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Section ConducheHelper.
    Context {Γ l1 l2 A B C}
      {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B]}
      {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C]}
      (RAC : trans@{i j k l i' j' k' l' v} RAB RBC)
      {a b} (hab : [Γ ||-<l1> a ≅ b : _ | RAC.(transRed)]).

      #[local]
      Lemma factor_right : [Γ ||-<l2> a ≅ b : _ | RBC].
      Proof.
        now eapply (symLR RBC).(symRedTm), irrLR, (symLR RAC.(transRed)).(symRedTm).
      Qed.

      #[local]
      Lemma factor_left : [Γ ||-<l1> a ≅ a : _ | RAB].
      Proof.
        eapply irrLR, RAC.(transRedTm).
        2: eapply irrLR, (symLR RAB).(symRedTm).
        all: now eapply irrLR.
      Qed.

      Definition factor : [Γ ||-<l1> a ≅ a : _ | RAB] × [Γ ||-<l2> a ≅ b : _ | RBC] :=
        (factor_left, factor_right).
  End ConducheHelper.

  Definition transPolyRed {Γ l1 l2 A1 B1 C1 A2 B2 C2}
    (PAB : PolyRed@{i j k l} Γ l1 A1 B1 A2 B2)
    (PBC : PolyRed@{i' j' k' l'} Γ l2 B1 C1 B2 C2)
    (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > B1⟨ρ⟩ ≅ C]),
      trans@{i j k l i' j' k' l' v} (PolyRed.shpRed PAB ρ h) RBC)
    (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
      (ha : [PolyRed.shpRed PAB ρ h | Δ ||- a ≅ b: _]) l2 C
      (RBC : [Δ ||-< l2 > B2[b .: ρ >> ids] ≅ C]),
      trans@{i j k l i' j' k' l' v} (PolyRed.posRed PAB ρ h ha) RBC) :
    PolyRed@{i j k l} Γ l1 A1 C1 A2 C2.
  Proof.
    unshelve econstructor.
    - intros; unshelve eapply transRed, ihdom.
      2: eapply PBC.(PolyRed.shpRed).
      all: tea.
    - cbn; intros ????? hab.
      pose proof (factor _ hab) as [haa hab'].
      unshelve eapply transRed, ihcod.
      2: now eapply PBC.(PolyRed.posRed).
      all: tea.
  Qed.

  Context {Γ : list term} {l1 l2 : TypeLevel} {A B C : term}.

  Definition transLRne (neAB : neRedTy (term := term) (U := U) Γ A B)
    (neBC : neRedTy (term := term) (U := U) Γ B C) :
    neRedTy.tyL neBC = neRedTy.tyR neAB ->
    trans@{i j k l i' j' k' l' v} (LRne_ l1 neAB) (LRne_ l2 neBC).
  Proof.
    unshelve econstructor.
    + apply LRne_; destruct neAB, neBC;  unshelve econstructor.
      3,4: tea.
      cbn in *; subst; now etransitivity.
    + cbn; intros ??? rtu ruv.
      pose proof (whredtm_det (whredtmR rtu) (whredtmL ruv)).
      assert [Γ |- neRedTy.tyL neBC ≅ neRedTy.tyL neAB].
      1:{ symmetry; destruct neBC, neAB; cbn in *; subst;
        eapply convty_term, convtm_convneu; tea.
        exact (isPosType_U (isType := isType) (isPosType := isPosType) (whne := whne)). }
      destruct rtu, ruv; cbn in *; subst.
      econstructor; cbn; [tea|..].
      * eapply redtmwf_conv; tea.
      * etransitivity; tea; now eapply convneu_conv.
  Qed.

  Section transΠ.
    Context (ΠAB : [Γ ||-Π<l1> A ≅ B]) (ΠBC : [Γ ||-Π<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΠAB)⟨ρ⟩ ≅ C]),
        trans@{i j k l i' j' k' l' v} (PolyRed.shpRed ΠAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΠAB ρ h | Δ ||- a ≅ b: _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΠAB) [b .: ρ >> ids] ≅ C]),
        trans@{i j k l i' j' k' l' v} (PolyRed.posRed ΠAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΠBC = ParamRedTy.domR ΠAB)
      (eqcod : ParamRedTy.codL ΠBC = ParamRedTy.codR ΠAB).

    Let eqΠ : outTyL ΠBC = outTyR ΠAB.
    Proof. cbn; now rewrite eqdom, eqcod. Qed.

    Definition transΠ : [Γ ||-Π<l1> A ≅ C].
    Proof.
      destruct ΠAB, ΠBC; econstructor; tea; cbn in *; subst.
      1,2: now etransitivity.
      now eapply transPolyRed.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    #[local]
    Definition piRedTmLeft {t} : PiRedTm (Lam := Lam) ΠAB t -> PiRedTm (Lam := Lam) transΠ t.
    Proof.
      intros [?? isfun]; cbn in *; econstructor; tea.
      destruct isfun as [???? eqbody|]; constructor; tea.
      intros; unshelve eapply irrLR, eqbody; tea.
      now eapply irrLR.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    #[local]
    Definition piRedTmRight {t} : PiRedTm (Lam := Lam) ΠBC t -> PiRedTm (Lam := Lam) transΠ t.
    Proof.
      intros [?? isfun]; econstructor; cbn in *.
      1: eapply redtmwf_conv; tea; rewrite eqΠ; symmetry; eapply ParamRedTy.eq.
      destruct isfun as [???? eqbody|]; constructor; tea.
      - etransitivity; tea; cbn; rewrite eqdom; apply ParamRedTy.eqdom.
      - intros ??? ρ h hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        9: now unshelve eapply eqbody.
        1,2: tea.
        eapply (symLR _).(symRedTm).
        unshelve eapply irrLR, eqbody; tea.
        now eapply irrLR, (symLR _).(symRedTm).
      - eapply convneu_conv; tea; cbn; rewrite eqΠ; symmetry; apply ParamRedTy.eq.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    Definition transLRΠ : trans@{i j k l i' j' k' l' v} (LRPi' ΠAB) (LRPi' ΠBC).
    Proof.
      exists (LRPi' transΠ); intros ??? [? ru ? appl] [ru' ? ? appr].
      pose proof (equ := whredtm_det (whredtm ru) (whredtm ru')); cbn in equ.
      unshelve econstructor.
      - now eapply piRedTmLeft.
      - now eapply piRedTmRight.
      - cbn; etransitivity; tea.
        replace (PiRedTmEq.nf ru) with (PiRedTmEq.nf ru').
        eapply convtm_conv; tea; cbn in *; rewrite eqΠ; symmetry;apply ParamRedTy.eq.
      - intros ????? hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        8: eapply appl.
        3,4: tea.
        3: now eapply PolyRed.posRed.
        replace (PiRedTmEq.nf ru) with (PiRedTmEq.nf ru').
        unshelve eapply appr; tea.
    Qed.

  End transΠ.

  End TransitivityLemmas.

End Transitivity.
