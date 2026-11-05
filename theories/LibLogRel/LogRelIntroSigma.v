(** Reducibility of the domain and codomain of a reducible Σ type, and
    of the projections of a reducible pair, for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d, up
    to sndRed. Moved here from the copies of
    LogicalRelation/Introductions/Sigma.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the typing of
    projections and the well-formedness of contexts proved by the fields
    ty_fst, ty_snd and wfc_wft, where the rows used their gen_typing
    hints; sndRed, a headline theorem, is restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelInstKripke, .LogRelNormalRed, .LogRelReductionLemmas,
    .LogRelReduction, .LogRelWeakening, .LogRelIntroUniverse,
    .LogRelIntroPoly, .WellTypedForms, Equations, Stdlib.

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
  LogRelWeakening LogRelIntroUniverse LogRelIntroPoly.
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

Section SigmaRed.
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

  Lemma redΣdom {Γ F F' G G' l} : [Γ ||-<l> Sig F G ≅ Sig F' G'] -> [Γ ||-<l> F ≅ F'].
  Proof.
    intros RΣ0; unshelve eapply (instKripke _ (normRedΣ RΣ0).(PolyRed.shpRed)).
    escape; now eapply wfc_wft.
  Qed.

  Lemma redΣcod {Γ F F' G G' l} : [Γ ||-<l> Sig F G ≅ Sig F' G'] -> [Γ,, F ||-<l> G ≅ G'].
  Proof.
    intros RΣ0; unshelve eapply (instKripkeFam _ (normRedΣ RΣ0).(PolyRed.posRed)).
    escape; now eapply wfc_wft.
  Qed.

  Lemma redΣcodfst {Γ F F' G G' l} (RΣ: [Γ ||-<l> Sig F G ≅ Sig F' G']) [RA : [Γ ||-<l> F ≅ F']] [a a'] :
    [_ ||-<l> a ≅ a' : _ | RA] -> [Γ ||-<l> G[a..] ≅ G'[a'..]].
  Proof.
    intros Ra.
    unshelve now eapply (instKripkeSubst (normRedΣ RΣ).(PolyRed.posRed)); eapply irrLR.
    apply (redΣdom (LRSig' (normRedΣ RΣ))).
  Qed.

  Import LogRelSig.SigRedTmEq(nf, ispair, redL, redR, eq, eqFst, eqSnd).

  Lemma isLRPair_isWfPair {Γ A A' B B' l p} (ΣA : [Γ ||-<l> Sig A B ≅ Sig A' B'])
    (RΣ := (normRedΣ ΣA))
    (Rp : isLRPair (Pair := Pair) RΣ p) :
      isWfPair Γ A B p.
  Proof.
    assert (wfΓ: [|- Γ]) by (escape; now eapply wfc_wft).
    destruct Rp as [???? wtdom convtydom wtcod convtycod rfst rsnd|].
    2: now econstructor.
    pose proof (Ra := instKripkeTm wfΓ rfst).
    pose proof (instKripkeSubst RΣ.(PolyRed.posRed) _ Ra).
    epose proof (hb := rsnd _ wk_id wfΓ).
    cbn -[wk_id] in *.
    escape; rewrite <-eq_subst_scons,wk_id_ren_on in EscLhb.
    now econstructor.
  Qed.

  Section Helpers.
  Context {Γ l A A'} (RA : [Γ ||-Σ<l> A ≅ A'])
    {t u} (Rt : SigRedTm (Pair := Pair) RA t) (Ru : SigRedTm (Pair := Pair) RA u).

  Lemma build_sigRedTmEq
    (eqnf : [Γ |- nf Rt ≅ nf Ru : ParamRedTy.outTyL RA])
    (wfΓ : [|- Γ])
    (Rfst : [ instKripke wfΓ RA.(PolyRed.shpRed) | _ ||- Fst (nf Rt) ≅ Fst (nf Ru) : _ ])
    (Rsnd : [ instKripkeSubst RA.(PolyRed.posRed) _ Rfst | _ ||- Snd (nf Rt) ≅ Snd (nf Ru) : _ ]) :
    [LRSig' RA | _ ||- t ≅ u : _].
  Proof.
    unshelve eexists Rt Ru _; tea.
    - intros; now unshelve now eapply irrLR; rewrite 2!wk_fst; eapply wkLR.
    - intros; eapply irrLREq.
      2: now unshelve now rewrite 2!wk_snd; eapply wkLR.
      rewrite wk_fst; now rewrite subst_ren_subst_mixed.
  Qed.

  Lemma redtmwf_fst {F G f f'} :
    [ Γ |- f :⤳*: f' : Sig F G ] ->
    [ Γ |- Fst f :⤳*: Fst f' : F ].
  Proof.
    intros [] ; constructor; [| now eapply redtm_fst].
    now eapply ty_fst.
  Qed.

  Lemma redtmwf_snd {F G f f'} :
    [ Γ |- f :⤳*: f' : Sig F G ] ->
    [ Γ |- G[(Fst f)..] ≅ G[(Fst f')..]] ->
    [ Γ |- Snd f :⤳*: Snd f' : G[(Fst f)..] ].
  Proof.
    intros [] ? ; constructor; [| now eapply redtm_snd].
    eapply ty_conv; [| now symmetry]; now eapply ty_snd.
  Qed.
  End Helpers.

  Lemma build_sigRedTmEq' {Γ l F F' G G'}
    (RΣ0 : [Γ ||-<l> Sig F G ≅ Sig F' G'])
    (RΣ := normRedΣ RΣ0)
    {t u} (Rt : SigRedTm (Pair := Pair) RΣ t) (Ru : SigRedTm (Pair := Pair) RΣ u)
    (Rdom := redΣdom RΣ0)
    (Rfst : [ Rdom | _ ||- Fst (nf Rt) ≅ Fst (nf Ru) : _ ])
    (Rcod := instKripkeSubst RΣ.(PolyRed.posRed) _ Rfst)
    (Rsnd : [ Rcod | _ ||- Snd (nf Rt) ≅ Snd (nf Ru) : _ ]) :
    [LRSig' RΣ | _ ||- t ≅ u : _].
  Proof.
    unshelve eapply (build_sigRedTmEq _ Rt Ru).
    1: escape; now eapply wfc_wft.
    1,3: eapply irrLREq; tea; reflexivity.
    pose proof (redΣcod RΣ0); escape.
    eapply (convtm_eta_sig (term := term) (Sig := Sig)); cbn in *; tea; destruct Rt, Ru; cbn in *.
    all: first [now eapply isLRPair_isWfPair | now eapply tmr_wf_r].
  Qed.

  Lemma fstRed {l Δ F F' G G' p p'}
    (RΣ : [Δ ||-<l> Sig F G ≅ Sig F' G'])
    (RF : [Δ ||-<l> F ≅ F'])
    (Rp : [Δ ||-<l> p ≅ p' : _ | LRSig' (normRedΣ RΣ)]) :
    [Δ ||-<l> Fst p ≅ Fst p' : _ | RF].
  Proof.
    eapply redSubstTmEq; cycle 1.
    + eapply redtm_fst, tmr_wf_red; exact (SigRedTmEq.red (SigRedTmEq.redL Rp)).
    + eapply redtm_fst, tmr_wf_red.
      eapply redtmwf_conv.
      1:exact (SigRedTmEq.red (SigRedTmEq.redR Rp)).
      now escape.
    + unshelve eapply irrLR, instKripkeTm; cycle -1.
      1: intros; rewrite <- 2!wk_fst; now unshelve eapply (SigRedTmEq.eqFst Rp).
      escape; now eapply wfc_wft.
  Qed.

  Lemma sndRed {l Δ F F' G G'} {p p'}
    (RΣ : [Δ ||-<l> Sig F G ≅ Sig F' G'])
    (RΣn := LRSig' (normRedΣ RΣ))
    (Rp : [Δ ||-<l> p ≅ p' : _ | RΣn])
    (RGfstp : [Δ ||-<l> G[(Fst p)..] ≅ G'[(Fst p')..]]) :
    [Δ ||-<l> Snd p ≅ Snd p' : _ | RGfstp].
  Proof.
    eapply redSubstTmEq; cycle 1.
    + eapply redtm_snd, tmr_wf_red; exact (SigRedTmEq.red (SigRedTmEq.redL Rp)).
    + eapply redtm_snd, tmr_wf_red, redtmwf_conv.
      1: exact (SigRedTmEq.red (SigRedTmEq.redR Rp)).
      now escape.
    + assert (wfΔ : [|- Δ]) by (escape; now eapply wfc_wft).
      rewrite <-(wk_id_ren_on Δ (nf (redL Rp))), <-(wk_id_ren_on Δ (nf (redR Rp))).
      eapply irrLRConv, (SigRedTmEq.eqSnd Rp wk_id wfΔ).
      erewrite eq_subst_scons; eapply kripkeLRlrefl.
      1: intros; eapply (normRedΣ RΣ).(PolyRed.posRed); tea.
      symmetry; rewrite wk_fst, 2!wk_id_ren_on.
      eapply irrLREq; [now rewrite wk_id_ren_on|].
      eapply fstRed; now pose proof (redTmFwd' Rp) as [].
      Unshelve. 1: tea. now eapply redΣdom.
  Qed.

End SigmaRed.
