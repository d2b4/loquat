(** Validity of the natural numbers, as a type and as a term of the
    universe, of zero and successor, and of the recursor with its
    computation rules, for the systems built from LogRel-Coq that have
    Σ and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d. Moved
    here from the copies of Validity/Introductions/Nat.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the term formers found by instance resolution, the lifting of
    substitutions the systems' own, through SubstFunctionLaws, and the
    substitution of the formers, of the recursor and of the type of
    its successor case by BaseFormerLaws, ElimLaws and ElimSuccLaws;
    natElimValid and natElimSuccValid, headline theorems, are restated
    in the rows.

    System: LibLogRel. Layer: semantic metatheory.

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
  LogRelTransitivity LogRelTransitivityConsequences PackedPER LogRelNeutral
  LogRelWeakening LogRelReductionLemmas WhRenLaws ValidityDef
  ValidityInduction ValidityIrrelevance ValidityIrrelevancePER
  ValidityProperties ValidityEscape LogRelInstKripke LogRelNormalRed
  LogRelIntroUniverse LogRelIntroPoly LogRelIntroPi LogRelIntroApplication
  PERTacticsUF PERTactics ValidityTactics ValidityIntroUniverse
  ValidityIntroPoly ValidityIntroPi ValidityIntroApplication ValidityIntroVar
  ValidityIntroSimpleArr LogRelIntroNat.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws ElimLaws ElimSuccLaws.
From Loquat.LibLogRel.Syntax Require SubstLemmas.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Nat.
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
    {subst_fun : (nat -> term) -> term -> term}
    {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    {ELaws : ElimLaws (Rel := Rel) (NatElim := NatElim)
      (EmptyElim := EmptyElim)}
    {ESLaws : ElimSuccHypLaws (Rel := Rel) (Prod := Prod) (Nat := Nat)
      (Succ := Succ) elimSuccHypTy}
    {EqDecT : EqDec term}.


  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perSubst.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

  (** The substitution lemmas of LibLogRel.Syntax at the systems'
      functions, and the laws of the formers with their class given, so
      that rewriting finds them. *)
  Local Notation singleSubstComm' :=
    (SubstLemmas.singleSubstComm' subst_fun up_ren_fun up_subst_fun).
  Local Notation up_single_subst :=
    (SubstLemmas.up_single_subst subst_fun up_ren_fun up_subst_fun).
  Local Notation liftSubst_scons_eq :=
    (SubstLemmas.liftSubst_scons_eq subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_natElim :=
    (ElimLaws.subst_natElim subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_prod := (PiLaws.subst_prod subst_fun up_ren_fun up_subst_fun).
  Local Definition Nat_subst' := Nat_subst (BaseFormerLaws := BLaws).
  Local Definition Zero_subst' := Zero_subst (BaseFormerLaws := BLaws).
  Local Definition U_subst' := U_subst (BaseFormerLaws := BLaws).
  Local Definition Succ_subst' := Succ_subst (elimSuccHypTy := elimSuccHypTy).
  Local Definition App_subst' := App_subst (PiLaws := PLaws).
  Local Definition ESeq := elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy).

(** The type of the successor case substituted, at the systems'
    lifting of substitutions. *)
Lemma subst_elimSuccHypTy P (σ : nat -> term) :
  (elimSuccHypTy P)[σ] = elimSuccHypTy P[up_subst_fun σ].
Proof.
  rewrite 2!ESeq, subst_prod, Nat_subst', subst_arr; do 3 f_equal.
  rewrite 2!subst_comp; apply subst_ext; intros [|n]; cbv [funcomp]; cbn.
  - rewrite Succ_subst', Rel_subst, (up_subst_fun_eq (up_subst_fun := up_subst_fun) σ 0).
    cbn; rewrite subst_var; cbn; now rewrite (Rel_ids (PLaws := PLaws) 0).
  - rewrite subst_var, (up_subst_fun_eq (up_subst_fun := up_subst_fun) σ (↑ n)),
      (up_subst_fun_eq (up_subst_fun := up_subst_fun) σ (S n)); cbn.
    rewrite !(ren_as_subst ↑ (σ n)), subst_comp; apply subst_ext; intros m.
    cbv [funcomp]; now rewrite subst_var.
Qed.

Lemma natValid {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) : [Γ ||-v<l> Nat | VΓ].
Proof.
  constructor; intros; rewrite 2!Nat_subst'; now apply natRed.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma natValidU {Γ} (VΓ : [||-v Γ]):  [Γ ||-v<one> Nat : U | VΓ | UValid VΓ].
Proof.
  constructor; intros; rewrite 2!Nat_subst'.
  eapply irrLREq; [now rewrite U_subst' | exact (natTermRed wfΔ)].
Qed.

Lemma zeroValid {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']):
  [Γ ||-v<l> Zero : Nat | VΓ | natValid VΓ].
Proof.
  constructor; intros; rewrite 2!Zero_subst'.
  eapply (irrLREq (LRNat_ l (natRedTy wfΔ))); [now rewrite Nat_subst' |].
  exact zeroRed.
Qed.

Lemma succValid' {Γ Γ' A A' l n n'} (VΓ : [||-v Γ ≅ Γ'])
  (VN : [Γ ||-v<l> A ≅ A' | VΓ])
  (eqA : A = Nat)
  (Veqn : [Γ ||-v<l> n ≅ n' : A | VΓ | VN]) :
  [Γ ||-v<l> Succ n ≅ Succ n' : A | VΓ | VN].
Proof.
  subst; constructor; intros; instValid Vσσ'; rewrite 2!Succ_subst'.
  eapply (irrLREq (LRNat_ l (natRedTy wfΔ))); [now rewrite Nat_subst' |].
  apply succRed; eapply irrLREq; [| exact RVeqn]; now rewrite Nat_subst'.
Qed.

Lemma succValid {Γ Γ' l n n'} (VΓ : [||-v Γ ≅ Γ'])
  (Veqn : [Γ ||-v<l> n ≅ n' : Nat | VΓ | natValid VΓ]) :
  [Γ ||-v<l> Succ n ≅ Succ n' : Nat | VΓ | natValid VΓ].
Proof.
  constructor; intros; instValid Vσσ'; rewrite 2!Succ_subst'.
  eapply (irrLREq (LRNat_ l (natRedTy wfΔ))); [now rewrite Nat_subst' |].
  apply succRed; eapply irrLREq; [| exact RVeqn]; now rewrite Nat_subst'.
Qed.

Section NatElimValid.
  Context {Γ Γ' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN).

  Lemma elimSuccHypTyValid {P Q}
    (VP : [Γ ,, (Nat : term) ||-v<l> P ≅ Q| VΓN]) :
    [Γ ||-v<l> elimSuccHypTy P  ≅ elimSuccHypTy Q | VΓ].
  Proof.
    rewrite 2!ESeq.
    unshelve eapply PiValid.
    1: exact VN.
    eapply simpleArrValid; tea.
    eapply substLiftS; tea.
    eapply succValid'; [apply Nat_ren|].
    eapply var0Valid.
    Unshelve. 3: exact SubstFunctionLaws_subst1.
  Qed.

  Lemma natElimCongValid {P P' hz hz' hs hs'}
    (VP : [Γ ,, (Nat : term) ||-v<l> P ≅ P' | VΓN ])
    (VPz := substS VP (zeroValid VΓ))
    (Vhz : [Γ ||-v<l> hz ≅ hz' : P[Zero..] | VΓ | VPz])
    (Vhs : [Γ ||-v<l> hs ≅ hs' : _ | VΓ | elimSuccHypTyValid VP])
    {n n'}
    (Vn : [Γ ||-v<l> n ≅ n' : Nat | VΓ | VN])
    (VPn := substS VP Vn)
    : [Γ ||-v<l> NatElim P hz hs n ≅ NatElim P' hz' hs' n' : _ | VΓ | VPn].
  Proof.
    pose proof (elimSuccHypTyValid VP).
    constructor; intros; instValid Vσσ'; epose proof (Vuσ := liftSubst' VN Vσσ').
    instValid Vuσ; cbn -[elimSuccHypTyValid] in *; escape.
    eapply irrLREq. 1: now rewrite singleSubstComm'.
    rewrite 2!subst_natElim.
    rewrite Nat_subst' in EscLRVP, EscRRVP, EscRVP.
    unshelve eapply natElimRedEq; tea.
    + now eapply natRedTy.
    + intros ?? Rn; rewrite 2!up_single_subst; eapply validTyExt; tea.
      unshelve econstructor; [exact Vσσ'|]; cbn.
      eapply irrLREq; [|exact Rn]; now rewrite Nat_subst'.
    + eapply irrLREq; [|exact RVn]; now rewrite Nat_subst'.
    + now rewrite <- 2!subst_elimSuccHypTy.
    + eapply irrLREq; tea; now rewrite singleSubstComm', Zero_subst'.
    + eapply irrLREq; tea; now rewrite subst_elimSuccHypTy.
Qed.
End NatElimValid.

Lemma natElimValid {Γ Γ' l P hz hz' hs hs' n n'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, (Nat : term) ||-v<l> P | VΓN])
    (VPz := substS VP (zeroValid VΓ))
    (Vhz : [Γ ||-v<l> hz ≅ hz' : P[Zero..] | VΓ | VPz])
    (Vhs : [Γ ||-v<l> hs ≅ hs' : _ | VΓ | elimSuccHypTyValid VΓ VP])
    (Vn : [Γ ||-v<l> n ≅ n' : _ | VΓ | VN])
    (VPn := substS VP Vn):
    [Γ ||-v<l> NatElim P hz hs n : _ | VΓ | VPn].
Proof. now eapply lrefl, natElimCongValid. Qed.

Section NatElimRedValid.
  Context {Γ Γ' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    { P P' hz hz' hs hs'}
    (VP : [Γ ,, (Nat : term) ||-v<l> P ≅ P' | VΓN ])
    (VPz := substS VP (zeroValid VΓ))
    (Vhz : [Γ ||-v<l> hz ≅ hz' : P[Zero..] | VΓ | VPz])
    (Vhs : [Γ ||-v<l> hs ≅ hs' : _ | VΓ | elimSuccHypTyValid VΓ VP]).

  Lemma natElimZeroValid  :
    [Γ ||-v<l> NatElim P hz hs Zero ≅ hz : _ | VΓ | VPz].
  Proof.
    eapply redSubstValid. 2: now eapply lrefl.
    constructor; intros; rewrite singleSubstComm', subst_natElim, Zero_subst'.
    instValid Vσσ'; instValid (liftSubst' VN Vσσ'); escape.
    rewrite Nat_subst' in *.
    eapply redtm_natElimZero; tea.
    + rewrite <- (Zero_subst' σ), <- singleSubstComm'; tea.
    + rewrite <- subst_elimSuccHypTy; tea.
  Qed.

  Lemma natElimSuccValid {n}
    (Vn : [Γ ||-v<l> n : Nat | VΓ | VN])
    (VPSn := substS VP (succValid _ Vn)) :
    [Γ ||-v<l> NatElim P hz hs (Succ n) ≅ App (App hs n) (NatElim P hz hs n) : _ | VΓ | VPSn].
  Proof.
    eapply redSubstValid.
    * constructor; intros.
      rewrite singleSubstComm', 2!App_subst', 2!subst_natElim, Succ_subst'.
      instValid Vσσ'; instValid (liftSubst' VN Vσσ'); escape.
      rewrite Nat_subst' in *.
      eapply redtm_natElimSucc; tea.
      + rewrite <- (Zero_subst' σ), <- singleSubstComm'; tea.
      + rewrite <- subst_elimSuccHypTy; tea.
    * eapply lrefl, simple_appValid.
      2: now eapply natElimCongValid.
      pose proof Vhs as Vhs0; revert Vhs0.
      generalize (elimSuccHypTyValid VΓ VP); rewrite 2!ESeq; intros VE Vhs0.
      eapply appcongValid'; tea.
      1: eapply irrValidTm; tea; now eapply natValid.
      rewrite subst_arr; do 2 f_equal.
      rewrite (SubstLemmas.liftSubst_scons_eq _ _ _ (FLaws := SubstFunctionLaws_subst1) ids).
      now rewrite Succ_subst', Rel_subst.
      Unshelve. 3: exact Vn. 2: exact l. 2: now eapply lrefl.
        eapply simpleArrValid; tea; now eapply substS.
  Qed.

End NatElimRedValid.

End Nat.
