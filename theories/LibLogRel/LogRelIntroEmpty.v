(** Reducibility of the empty type, of its code in the universe and of
    its eliminator, for the systems built from LogRel-Coq that have Σ
    and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Empty.v at commit 9ca549d.
    Moved here from the copies of LogicalRelation/Introductions/Empty.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter, the typing of the empty type proved by the field
    ty_empty and its being a type by the law isType_Empty, where the
    rows used their gen_typing hints and constructors; emptyElimRedEq,
    a headline theorem, is restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelInstKripke, .LogRelNormalRed, .LogRelReductionLemmas,
    .LogRelReduction, .LogRelWeakening, .LogRelNeutralLemmas,
    .LogRelNeutral, .LogRelIntroUniverse, Equations, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties SigIdGenericConsequences SigIdGenericDerived
  SigIdGenericEta GenericDeterminism NotationsLogRel LogRelPrelude
  LogRelUniverse LogRelNe LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig
  LogRelId LogRelDef LogRelHelper LogRelHelperId LogRelInduction
  LogRelWhRedTy LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper
  LogRelEscape LogRelInversion LogRelFold LogRelIrrelevanceSigId
  LogRelIrrelevance LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER
  LogRelInstKripke LogRelNormalRed LogRelReductionLemmas LogRelReduction
  LogRelWeakening LogRelNeutralLemmas LogRelNeutral LogRelIntroUniverse.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Loquat.LibLogRel Require Import WhRenLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section EmptyRed.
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
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {BLaws : BaseFormerLaws (U := U) (Nat := Nat) (Zero := Zero) (Succ := Succ)
      (Empty := Empty)}
    `{!WhRenLaws isType isPosType whnf whne}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  (** The relation at a reducible type whose universe instance is fixed
      by the section, as RN's below, is a PER that resolution does not
      find through perLRTm; apply finds it. *)
  #[local] Hint Extern 1 (PER (LRPack.eqTm _)) => apply perLRTm : typeclass_instances.

  Lemma emptyRedTy {Γ} : [|- Γ] ->
    EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ Empty Empty.
  Proof.
    intros; constructor; eapply redtywf_refl, wft_term, ty_empty; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma emptyRed {Γ l} : [|- Γ] -> [Γ ||-<l> (Empty : term)].
  Proof. intros; now apply LREmpty_, emptyRedTy. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma emptyURedTm {Δ l} (wfΔ : [|-Δ]) :
    URedTm.URedTm (term := term) (U := U) (isType := isType) l Δ (Empty : term).
  Proof.
    exists Empty; [| exact isType_Empty].
    eapply redtmwf_refl, ty_empty; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma emptyTermRed {Δ} (wfΔ : [|-Δ]) :
    [Δ ||-<one> (Empty : term) : U | LRU_ (redUOneCtx wfΔ)].
  Proof.
    unshelve eexists (emptyURedTm wfΔ) (emptyURedTm wfΔ); cbn.
    1: now eapply convtm_empty.
    now eapply (emptyRed (l:=zero)).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Section EmptyElimRedEq.
    Context {Γ : list term} {l} {P Q : term}
      (wfΓ : [|- Γ])
      (NN : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ Empty Empty)
      (RN := LREmpty_ _ NN)
      (WtP : [Γ,, (Empty : term) |- P])
      (WtQ : [Γ,, (Empty : term) |- Q])
      (eqPQ : [Γ,, (Empty : term) |- P ≅ Q])
      (RPQext : forall n n', [Γ ||-<l> n ≅ n' : _ | RN] -> [Γ ||-<l> P[n..] ≅ Q[n'..]]).

    #[local]
    Lemma RPext : forall n n' (Rn : [Γ ||-<l> n ≅ n' : _ | RN]),
        [Γ ||-<l> P[n..] ≅ P[n'..] ].
    Proof.
      intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
    Qed.

    Lemma emptyElimRedEq n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]) :
      [Γ ||-<l> EmptyElim P n ≅ EmptyElim Q n' : _ | RPQext _ _ Rnn' ].
    Proof.
      pose proof (redTmFwd' Rnn') as [].
      depelim Rnn' ; eapply redSubstTmEq; cycle 1.
      + eapply redtm_emptyelim; tea; now eapply tmr_wf_red.
      + eapply redtm_emptyelim; tea; now eapply tmr_wf_red.
      + destruct eq; eapply irrLRConv.
        2: eapply neNfTermEq; constructor; [now eapply ty_emptyElim |..].
        - eapply RPext; now symmetry.
        - eapply ty_conv; [now eapply ty_emptyElim|].
          symmetry; now eapply escapeEq, RPQext.
        - now eapply convneu_emptyElim.
        Unshelve. now eapply lrefl, RPQext.
    Qed.
  End EmptyElimRedEq.

End EmptyRed.
