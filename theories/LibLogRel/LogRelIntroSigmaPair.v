(** Reducibility of pairs and of their projections, and the η law of
    reducible terms of Σ types, for the systems built from LogRel-Coq
    that have Σ and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d,
    from pairFstRed to the end. Moved here from the copies of
    LogicalRelation/Introductions/SigmaPair.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the
    well-formedness of contexts proved by the field wfc_wft, where the
    rows used their gen_typing hints; sigEtaRed and pairCongRed, headline
    theorems, are restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelInstKripke, .LogRelNormalRed, .LogRelReductionLemmas,
    .LogRelReduction, .LogRelWeakening, .LogRelIntroUniverse,
    .LogRelIntroPoly, .LogRelIntroSigma, .WellTypedForms, Equations,
    Stdlib.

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
  LogRelWeakening LogRelIntroUniverse LogRelIntroPoly LogRelIntroSigma.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Loquat.LibLogRel Require Import WhRenLaws WellTypedForms.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section SigmaPair.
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

  Import LogRelSig.SigRedTmEq(nf, ispair, redL, redR, eq, eqFst, eqSnd).

  Lemma pairFstRed {Γ A A' B B' a a' b b' l}
    (RA : [Γ ||-<l> A ≅ A'])
    (RB : [Γ ,, A ||-<l> B ≅ B'])
    (WtB' : [Γ ,, A' |- B'])
    (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
    (Ra : [Γ ||-<l> a ≅ a' : A | RA])
    (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
    [Γ ||-<l> Fst (Pair A B a b) ≅ Fst (Pair A' B' a' b') : _ | RA].
  Proof.
    escape.
    eapply redSubstTmEq; tea.
    1,2: eapply redtm_fst_beta; tea; now eapply ty_conv.
  Qed.

  Lemma pairFstRed' {Γ A A' B B' a a' b b' l}
    (RA : [Γ ||-<l> A ≅ A'])
    (RB : [Γ ,, A ||-<l> B ≅ B'])
    (WtB' : [Γ ,, A' |- B'])
    (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
    (Ra : [Γ ||-<l> a ≅ a' : A | RA])
    (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
    [Γ ||-<l> Fst (Pair A B a b) ≅ Fst (Pair A' B' a' b') : _ | RA]
    × [Γ ||-<l> Fst (Pair A B a b) ≅ a : _ | lrefl RA]
    × [Γ ||-<l> Fst (Pair A' B' a' b') ≅ a' : _ | urefl RA ].
  Proof.
    escape.
    eapply redSubstTmEq'; tea.
    1,2: eapply redtm_fst_beta; tea; now eapply ty_conv.
  Qed.

  Lemma pairSndRed {Γ A A' B B' a a' b b' l}
    (RA : [Γ ||-<l> A ≅ A'])
    (RB : [Γ ,, A ||-<l> B ≅ B'])
    (WtB' : [Γ ,, A' |- B'])
    (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
    (RBfst : [Γ ||-<l> B[(Fst (Pair A B a b))..] ≅ B'[(Fst (Pair A' B' a' b'))..]])
    (RBfsta : [Γ ||-<l> B[a..] ≅ B[(Fst (Pair A B a b))..]])
    (Ra : [Γ ||-<l> a ≅ a' : A | RA])
    (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
    [Γ ||-<l> Snd (Pair A B a b) ≅ Snd (Pair A' B' a' b') : _ | RBfst ].
  Proof.
    escape.
    eapply redSubstTmEq; tea.
    1: now eapply irrLRConv.
    1,2: eapply redtm_snd_beta; tea; now eapply ty_conv.
  Qed.


  Lemma sigEtaRed {Γ A A' B B' l p p'}
    (RΣ0 : [Γ ||-<l> Sig A B ≅ Sig A' B'])
    (RΣn := normRedΣ RΣ0)
    (RΣ := LRSig' RΣn)
    (RA : [Γ ||-<l> A ≅ A'])
    (RBfst : [Γ ||-<l> B[(Fst p)..] ≅ B'[(Fst p')..]])
    (Rp : [Γ ||-<l> p : _ | RΣ])
    (Rp' : [Γ ||-<l> p' : _ | RΣ])
    (Rfstpp' : [Γ ||-<l> Fst p ≅ Fst p' : _ | RA])
    (Rsndpp' : [Γ ||-<l> Snd p ≅ Snd p' : _ | RBfst]) :
    [Γ ||-<l> p ≅ p' : _ | RΣ].
  Proof.
    pose proof (redTmFwd' Rp) as [Rpnf _ _ _ _]; pose proof (Rpnf1 := fstRed _ RA Rpnf).
    pose proof (redTmFwd' Rp') as [Rpnf' _ _ _ _]; pose proof (Rpnf1' := fstRed _ RA Rpnf').
    unshelve eapply (build_sigRedTmEq' _ Rp.(redL) Rp'.(redL)).
    - transitivity (Fst p); [symmetry|transitivity (Fst p')]; now eapply irrLR.
    - pose proof (RBB' := instKripkeSubst RΣn.(PolyRed.posRed)).
      pose proof (RB := instKripkeSubst (kripkeLRlrefl RΣn.(PolyRed.posRed))).
      pose proof (RB' := instKripkeSubst (kripkeLRurefl RΣn.(PolyRed.posRed))).
      pose proof (RBpnf1 := RBB' _ _ _ Rpnf1); pose proof (sndRed _ Rpnf RBpnf1).
      pose proof (RBpnf1' := RBB' _ _ _ Rpnf1'); pose proof (sndRed _ Rpnf' RBpnf1').
      cbn in *; eapply irrLR.
      eapply ((transLR _ _).(transRedTm) _ (Snd p)).
      1: symmetry; eapply irrLRConv; tea; exact (RB _ _ _ Rpnf1).
      eapply ((transLR _ _).(transRedTm) _ (Snd p')); tea.
      eapply irrLRConv; [|tea].
      eapply RBB', urefl; tea.
      Unshelve.
      3: eapply RB', urefl; tea.
      eapply RB; now symmetry.
  Qed.


  Lemma mkPair_isLRPair {Γ A A' A1 B B' B1 a1 b1 l}
    (RΣ0 : [Γ ||-<l> Sig A B ≅ Sig A' B'])
    (RΣ := normRedΣ RΣ0)
    (RA1 : [Γ ||-<l> A ≅ A1])
    (RB1 : [Γ ||-<l> B[a1..] ≅ B1[a1..]])
    (Ra1 : [Γ ||-<l> a1 : _ | RA1])
    (Rb1 : [Γ ||-<l> b1 : _ | RB1])
  : isLRPair (Pair := Pair) RΣ (Pair A1 B1 a1 b1).
  Proof.
    escape.
    unshelve eapply PairLRPair; tea; intros.
    - now unshelve now eapply irrLR, wkLR.
    - now unshelve now eapply irrLREq, wkLR; tea; rewrite subst_ren_subst_mixed.
  Qed.

  Definition pairSigRedTm {Γ A A' A1 B B' B1 a1 b1 l}
    (RΣ0 : [Γ ||-<l> Sig A B ≅ Sig A' B'])
    (RΣ1 : [Γ ||-<l> Sig A B ≅ Sig A1 B1])
    (RΣ := normRedΣ RΣ0)
    (Ra1 : [Γ ||-<l> a1 : _ | redΣdom RΣ0])
    (Rb1 : [Γ ||-<l> b1 : _ | redΣcodfst RΣ0 Ra1])
  : SigRedTm (Pair := Pair) RΣ (Pair A1 B1 a1 b1).
  Proof.
    exists (Pair A1 B1 a1 b1); pose proof (RA := redΣdom RΣ1);
      pose proof (RB := redΣcodfst RΣ1 (fst (irrLR _ RA _ _) Ra1)).
    + eapply redtmwf_refl; cbn.
      assert (wfΓ : [|- Γ]) by (escape; now eapply wfc_wft).
      assert [_ ||-<l> a1 : _ | urefl RA ] by now eapply irrLRConv.
      pose proof (instKripkeFamConv wfΓ (normRedΣ RΣ1).(PolyRed.posRed)).
      assert [_ ||-<l> b1 : _ | urefl RB ] by now eapply irrLRConv.
      escape.
      eapply ty_conv; [ eapply ty_pair; tea| now symmetry].
    + now unshelve now eapply mkPair_isLRPair; eapply irrLR.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma pairCongRed {Γ A A' B B' a a' b b' l}
    (RΣ0 : [Γ ||-<l> Sig A B ≅ Sig A' B'])
    (RΣ := normRedΣ RΣ0)
    (RΣ' := LRSig' RΣ)
    (RA : [Γ ||-<l> A ≅ A'])
    (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
    (Ra : [Γ ||-<l> a ≅ a' : A | RA])
    (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
    [Γ ||-<l> Pair A B a b ≅ Pair A' B' a' b' : _ | RΣ'].
  Proof.
    assert (wfΓ : [|-Γ]) by (escape; now eapply wfc_wft).
    pose proof (convtyB := redΣcod RΣ').
    pose proof (wtB' := escape (symmetry (instKripkeFamConv wfΓ RΣ.(PolyRed.posRed)))).
    unshelve epose proof (pairFstRed' RA convtyB wtB' RBa Ra Rb) as (ff'&fa&fa').
    pose proof (RBconv := instKripkeSubst (kripkeLRlrefl RΣ.(PolyRed.posRed)) RA (fst (irrLR _ _ _ _) fa)).

    unshelve eapply build_sigRedTmEq'.
    + unshelve eapply pairSigRedTm; eapply lrefl; tea; now eapply irrLR.
    + unshelve eapply pairSigRedTm; tea; eapply urefl. now eapply irrLR.
      eapply irrLRConv; tea; eapply (instKripkeSubst (kripkeLRlrefl RΣ.(PolyRed.posRed)) RA Ra).
    + cbn; eapply irrLR, pairFstRed; tea.
    + unshelve now cbn; eapply irrLR; eapply pairSndRed; tea; symmetry.
      now eapply (instKripkeSubst RΣ.(PolyRed.posRed)).
  Qed.

End SigmaPair.
