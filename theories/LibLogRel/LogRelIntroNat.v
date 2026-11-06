(** Reducibility of the natural numbers, of their code in the universe,
    of zero and successor, and of the recursor applied to reducible
    arguments, for the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d.
    Moved here from the copies of LogicalRelation/Introductions/Nat.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter, the type of the successor case unfolded by the law
    elimSuccHypTy_eq of LibLogRel.Syntax.ElimSuccLaws where the rows
    unfolded their definition, and the typing of the formers proved by
    their fields where the rows used their gen_typing hints;
    natElimRedEq, a headline theorem, is restated in the rows, and
    elimSuccHypTy_subst, a lemma on the rows' definition, stays there.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelInstKripke, .LogRelNormalRed,
    .LogRelReductionLemmas, .LogRelReduction, .LogRelWeakening,
    .LogRelNeutralLemmas, .LogRelNeutral, .LogRelIntroUniverse,
    .LogRelIntroPoly, .LogRelIntroPi, .LogRelIntroApplication,
    .LogRelIntroSimpleArr, LibLogRel.Syntax.ElimSuccLaws,
    LibLogRel.Syntax.Syntax.SubstLemmas, Equations, Stdlib.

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
  SigIdGenericEta GenericDeterminism LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas LogRelTransitivityLemmasSigId
  LogRelTransitivity LogRelTransitivityConsequences PackedPER
  LogRelInstKripke LogRelNormalRed LogRelReductionLemmas LogRelReduction
  LogRelWeakening LogRelNeutralLemmas LogRelNeutral LogRelIntroUniverse
  LogRelIntroPoly LogRelIntroPi LogRelIntroApplication LogRelIntroSimpleArr.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws ElimSuccLaws
  SubstLemmas.
From Loquat.LibLogRel Require Import WhRenLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section NatRed.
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
    `{!WhRenLaws isType isPosType whnf whne}
    {ESLaws : ElimSuccHypLaws (Rel := Rel) (Prod := Prod) (Nat := Nat)
      (Succ := Succ) elimSuccHypTy}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  (** Resolution does not find the PER of the relation at RN below,
      a reducible type let-bound in a section context, through
      perLRTm; apply finds it. *)
  #[local] Hint Extern 1 (PER (LRPack.eqTm _)) => apply perLRTm : typeclass_instances.

  (** The law of the type of the successor case, at this system's. *)
  Local Definition ESeq := elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy).

  (** Substituting for the variable of a lifted substitution, at the
      generic substitution. *)
  Local Definition LSeq {t u v : term} :=
    liftSubst_scons_eq _ _ _ (FLaws := SubstFunctionLaws_subst1)
      (t := t) (u := u) (v := v) ids.

  (** The simple arrow, as the rows write it. *)
  Local Notation arr A B := (Prod A B⟨↑⟩).

  Lemma natRedTy {Γ} : [|- Γ] ->
    NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ Nat Nat.
  Proof.
    intros; constructor; eapply redtywf_refl, wft_term, ty_nat; tea.
  Qed.

  Definition natRed {Γ l} (wfΓ : [|- Γ]) : [Γ ||-<l> (Nat : term)] :=
    LRNat_ l (natRedTy wfΓ).

  Lemma natURedTm {Δ} (wfΔ : [|-Δ]) :
    URedTm.URedTm (term := term) (U := U) (isType := isType) zero Δ (Nat : term).
  Proof.
    exists Nat; [| exact isType_Nat].
    eapply redtmwf_refl, ty_nat; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma natTermRed {Δ} (wfΔ : [|-Δ]) :
    [Δ ||-<one> (Nat : term) : U | LRU_ (redUOneCtx wfΔ)].
  Proof.
    unshelve econstructor; try now eapply natURedTm.
    1: cbn; now eapply convtm_nat.
    eapply redTyRecBwd; now eapply natRed.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma zeroRed {Γ l A B}
    {NN : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B} :
    [Γ ||-<l> (Zero : term) : _ | LRNat_ l NN].
  Proof.
    assert [|-Γ] by (pose (LRNat_ l NN); escape; now eapply wfc_wft).
    exists Zero Zero.
    1,2: now eapply redtmwf_refl, ty_zero.
    1: now eapply convtm_zero.
    constructor.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma succRed {Γ l A A' n n'}
    {NN : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A A'} :
    [Γ ||-<l> n ≅ n' : _ | LRNat_ l NN] ->
    [Γ ||-<l> Succ n ≅ Succ n' : _ | LRNat_ l NN].
  Proof.
    intros h; pose proof (h' :=h); inversion h'; subst.
    escape; exists (Succ n) (Succ n').
    1,2: eapply redtmwf_refl, ty_succ; now eapply tmr_wf_l.
    + assert [|- Γ] by (eapply wfc_ty; exact EscLh).
      eapply convtm_succ, convtm_exp;
        [eapply tmr_wf_red, redL | eapply tmr_wf_red, redR
        | now eapply wft_term, ty_nat | now eapply tmr_wf_r
        | now eapply tmr_wf_r | now eapply convty_term, convtm_nat | exact eq].
    + now constructor.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Section NatElimRedEq.
    Context {Γ : list term} {l} {P Q hs hs' hz hz' : term}
      (NN : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ Nat Nat)
      (RN := LRNat_ _ NN)
      (WtP : [Γ ,, (Nat : term) |- P])
      (WtQ : [Γ ,, (Nat : term) |- Q])
      (eqPQ : [Γ,, (Nat : term) |- P ≅ Q])
      (RPQext : forall n n' (Rn : [Γ ||-<l> n ≅ n' : _ | RN]),
        [Γ ||-<l> P[n..] ≅ Q[n'..]])
      (RPQz := RPQext _ _ zeroRed)
      (Rhz : [Γ ||-<l> hz ≅ hz' : _ | RPQz])
      (RPQs : [Γ ||-<l> elimSuccHypTy P ≅ elimSuccHypTy Q])
      (Rhs : [Γ ||-<l> hs ≅ hs' : _ | RPQs ]) .

    #[local]
    Lemma natRPext : forall n n' (Rn : [Γ ||-<l> n ≅ n' : _ | RN]),
        [Γ ||-<l> P[n..] ≅ P[n'..]].
    Proof.
      intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
    Qed.

    Lemma natElimRedEqAux :
      (forall n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]),
        [Γ ||-<l> NatElim P hz hs n ≅ NatElim Q hz' hs' n' : _ | RPQext _ _ Rnn' ]) ×
      (forall n n' (Rnn' : NatPropEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ)
        Γ n n')
        (RP : [Γ ||-<l> P[n..] ≅ Q[n'..]]),
        [Γ ||-<l> NatElim P hz hs n ≅ NatElim Q hz' hs' n' : _ | RP ]).
    Proof.
      unshelve epose proof (h := NatRedTmEq._NatRedEqInduction (term := term)
        (Nat := Nat) (Zero := Zero) (Succ := Succ) (Γ := Γ)
        (fun n n' Rnn' => [Γ ||-<l> NatElim P hz hs n ≅ NatElim Q hz' hs' n' :
          _ | RPQext n n' Rnn'])
        (fun n n' _ => forall RP : [Γ ||-<l> P[n..] ≅ Q[n'..]],
          [Γ ||-<l> NatElim P hz hs n ≅ NatElim Q hz' hs' n' : _ | RP])
        _ _ _ _); cbv beta.
      - intros t u  nfL nfR redL redR ? prop ih.
        set (Rtu := Build_NatRedTmEq _ _ _ _ _ _ : [Γ ||-<l> t ≅ u : _ | RN]).
        pose proof (redTmFwd' Rtu) as []; eapply redSubstTmEq.
        + unshelve eapply irrLRConv, ih;
          first [eapply RPQext| eapply natRPext]; tea; now symmetry.
        + escape; eapply redtm_natelim; tea; now eapply tmr_wf_red.
        + escape; eapply redtm_natelim; tea; [..| now eapply tmr_wf_red].
          1,2: now eapply ty_conv.
      - intros; eapply redSubstTmEq.
        + eapply irrLR, Rhz.
        + escape; eapply redtm_natElimZero; tea.
        + escape; eapply redtm_natElimZero; tea.
          1,2: now eapply ty_conv.
      - intros n n' Rn ih ?; change [Γ ||-<l> n ≅ n' : _ | RN] in Rn.
        eapply redSubstTmEq; cycle 1.
        + escape; eapply redtm_natElimSucc; tea.
        + escape; eapply redtm_natElimSucc; tea.
          1,2: now eapply ty_conv.
        + assert [Γ ||-<l> arr P[n..] P[(Succ n)..] ≅ arr Q[n'..] Q[(Succ n')..]].
          1: now eapply ArrRedTy; eapply RPQext;[|eapply succRed].
          unshelve eapply simple_appcongTerm; [..| eauto]; tea.
          generalize RPQs Rhs; rewrite 2!ESeq; intros RPQs' Rhs'.
          unshelve (eapply irrLREq, appcongTerm; tea;
            now rewrite subst_arr, LSeq, Succ_subst,
              Rel_subst).
          now rewrite 2!subst_arr, 2!LSeq, 2!Succ_subst,
            2!Rel_subst.
      - intros n n' Rn RP0.
        pose proof (neNfTermEq RN Rn).
        eapply reflectLR.
        + escape; now eapply ty_natElim.
        + eapply ty_conv ; [| eapply escapeEq; now symmetry].
          escape; eapply ty_natElim; tea.
          all: now eapply ty_conv.
        + escape ; destruct Rn; now eapply convneu_natElim.
      - destruct h; split; assumption.
    Qed.

    Lemma natElimRedEq :
      (forall n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]),
        [Γ ||-<l> NatElim P hz hs n ≅ NatElim Q hz' hs' n' : _ | RPQext _ _ Rnn' ]).
    Proof. intros; now apply (fst natElimRedEqAux). Qed.
  End NatElimRedEq.

End NatRed.
