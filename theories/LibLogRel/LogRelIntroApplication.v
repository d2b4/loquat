(** Reducibility of application, for the systems built from LogRel-Coq
    that have Σ and identity types, generic over the terms: the
    congruence of application.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Application.v at commit 9ca549d.
    Moved here from the copies of LogicalRelation/Introductions/Application.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter;
    appcongTerm, a headline theorem, is restated in the rows. Its
    iteration along a list of arguments, AppsRel and appsTerm, is
    written here, for D5-Ind's eliminator (docs/plans/d5-families.md,
    part (i6a)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Stdlib Require List.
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
  SigIdGenericEta GenericDeterminism LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas LogRelTransitivityLemmasSigId
  LogRelTransitivity LogRelTransitivityConsequences PackedPER
  LogRelInstKripke LogRelNormalRed LogRelReductionLemmas.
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

Section Application.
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

  Lemma appcongTerm {Γ t t' u u' F F' G G' l l'}
    (RΠ : [Γ ||-<l> Prod F G ≅ Prod F' G'])
    {RF : [Γ ||-<l'> F ≅ F']}
    (Rtt' : [Γ ||-<l> t ≅ t' : Prod F G | RΠ])
    (Ruu' : [Γ ||-<l'> u ≅ u' : F | RF ])
    (RGu : [Γ ||-<l'> G[u..] ≅ G'[u'..]]) :
      [Γ ||-<l'> App t u ≅ App t' u' : G[u..] | RGu].
  Proof.
    set (RΠ' :=normRedΠ RΠ).
    assert [LRPi' RΠ' | _ ||- t ≅ t' : _ ] as [Rt Rt' ? app] by now eapply irrLREq.
    assert (wfΓ : [|-Γ]) by (escape; now eapply wfc_wft).
    eapply redSubstTmEq.
    + unshelve (eapply irrLREqCum, app; cbn; now erewrite eq_subst_scons); [|tea|].
      2: rewrite wk_id_ren_on; eapply irrLREqCum; tea; now rewrite wk_id_ren_on.
    + rewrite 2!wk_id_ren_on; eapply redtm_app; [now destruct (PiRedTmEq.red Rt)| now escape].
    + rewrite wk_id_ren_on; eapply redtm_app.
      2: eapply ty_conv; now escape.
      1: eapply redtm_conv; [now destruct (PiRedTmEq.red Rt')| now escape].
  Qed.

  (** [AppsRel Γ l T T' us us' V V']: the arguments [us] and [us'] are
      related along the Π-types [T] and [T'], each at the domain of the
      Π-type that the arguments before it give, and [V] and [V'] are
      the codomains the last of them gives. *)
  Fixpoint AppsRel (Γ : list term) (l : TypeLevel) (T T' : term) (us us' : list term)
    (V V' : term) {struct us} : Type :=
    match us, us' with
    | nil, nil => (T = V) × (T' = V')
    | cons u us, cons u' us' =>
      ∑ (A A' G G' : term) (RA : [Γ ||-<l> A ≅ A']),
        (T = Prod A G) × (T' = Prod A' G') × [Γ ||-<l> u ≅ u' : A | RA] ×
        AppsRel Γ l G[u..] G'[u'..] us us' V V'
    | _, _ => False
    end.

  (** Functions related at [T] and [T'], applied to arguments related
      along them, are related at the codomains: appcongTerm at each
      argument, the codomain's reducibility given by the Π-type's at
      the argument. *)
  Lemma appsTerm {Γ l} us : forall {us' T T' V V' t t'}
    (RT : [Γ ||-<l> T ≅ T']) (Rt : [Γ ||-<l> t ≅ t' : T | RT])
    (Rus : AppsRel Γ l T T' us us' V V') (RV : [Γ ||-<l> V ≅ V']),
    [Γ ||-<l> List.fold_left App us t ≅ List.fold_left App us' t' : V | RV].
  Proof.
    induction us as [|u us IH]; intros us' T T' V V' t t' RT Rt Rus RV.
    - destruct us' as [|u' us']; [|destruct Rus].
      destruct Rus as [-> ->]; cbn; now eapply irrLREq.
    - destruct us' as [|u' us']; [destruct Rus|].
      destruct Rus as (A & A' & G & G' & RA & -> & -> & Ru & Rus).
      assert (RG : [Γ ||-<l> G[u..] ≅ G'[u'..]])
        by exact (instKripkeSubst (normRedΠ RT).(PolyRed.posRed) RA Ru).
      exact (IH _ _ _ _ _ _ _ RG (appcongTerm RT Rt Ru RG) Rus RV).
  Qed.

End Application.
