(** Properties of valid substitutions for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    they are convertible, extend by a reducible term, weaken and lift
    under a binder, and validity of types and terms weakens by one
    variable and embeds in a higher level.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d, up to
    embValidTyOne. Moved here from the copies of Validity/Properties.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter, the term formers found by instance resolution, the
    lifting of substitutions the systems' own, through
    LibLogRel.Syntax.SubstitutionLaws's SubstFunctionLaws, and the
    rewriting that the rows did with AutoSubst's asimpl and bsimpl done
    by the laws of LibLogRel.Syntax.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelNeutral, LibLogRel.LogRelWeakening,
    .ValidityDef, .ValidityInduction, .ValidityIrrelevance,
    .ValidityIrrelevancePER, Equations, Stdlib.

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
  LogRelTransitivityConsequences PackedPER LogRelNeutral LogRelWeakening
  WhRenLaws ValidityDef ValidityInduction ValidityIrrelevance
  ValidityIrrelevancePER.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Properties.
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
    {EqDecT : EqDec term}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.

  (** Renaming by a well-formed weakening after a substitution is the
      substitution renamed, which the rows got from asimpl. *)
  Local Lemma subst_wk_ren {Γ Δ} (ρ : Γ ≤ Δ) σ (t : term) :
    t[σ]⟨ρ⟩ = t[σ⟨ρ⟩].
  Proof.
    transitivity (t[σ][ρ >> ids]); [exact (ren_as_subst _ _)|].
    rewrite subst_comp; apply subst_ext; intros n; cbv [funcomp].
    symmetry; exact (ren_as_subst _ _).
  Qed.

Lemma wellformedSubstEq {Γ Γ' σ σ' Δ} (VΓ : [||-v Γ ≅ Γ' ]) (wfΔ : [|- Δ]) :
  [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ] -> [Δ |-s σ ≅ σ' : Γ].
Proof.
  revert Δ wfΔ σ σ'; indValid VΓ.
  - intros. apply conv_sempty.
  - intros * ih ???? []. apply conv_scons.
    + now eapply ih.
    + now escape.
Qed.

Lemma consSubst {Γ Γ' σ σ' t u l A A' Δ} (VΓ : [||-v Γ ≅ Γ']) (wfΔ : [|- Δ])
  (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ])
  (Vtu : [Δ ||-<l> t ≅ u : A[σ] | validTyExt VA wfΔ Vσσ']) :
  [Δ ||-v (t .: σ) ≅  (u .: σ') : Γ ,, A | validSnoc VΓ VA | wfΔ ].
Proof.
  unshelve econstructor; tea.
Qed.

Lemma consValidSubst {Γ Γ' σ σ' t u l A A' Δ} {VΓ : [||-v Γ ≅ Γ']} {wfΔ : [|- Δ]}
  (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ])
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]}
  (Vt : [Γ ||-v<l> t ≅ u : A | VΓ | VA]) :
  [Δ ||-v (t[σ] .: σ) ≅  (u[σ'] .: σ') : Γ ,, A | validSnoc VΓ VA | wfΔ ].
Proof.
  unshelve econstructor; intros; tea.
  now apply validTmExt.
Qed.

Lemma wkSubst {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) :
  forall {σ σ' Δ Δ'}  (wfΔ : [|- Δ]) (wfΔ' : [|- Δ']) (ρ : Δ' ≤ Δ),
  [Δ  ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] ->
  [Δ' ||-v σ ⟨ ρ ⟩ ≅ σ' ⟨ ρ ⟩ : Γ | VΓ | wfΔ' ].
Proof.
  indValid VΓ.
  - constructor.
  - intros * ih * [tl hd]; unshelve econstructor.
    + eapply ih ; eassumption.
    + eapply irrLREq.
      2: now unshelve now eapply wkLR.
      now rewrite subst_wk_ren.
Qed.

Lemma wk1Subst {Γ Γ' σ σ' Δ F} (VΓ : [||-v Γ ≅ Γ'])
  (wfΔ : [|- Δ]) (wfF : [Δ |- F]) :
  [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] ->
  let ρ := @wk1 _ _ _ Δ F in
  [Δ ,, F ||-v σ ⟨ ρ ⟩ ≅ σ' ⟨ ρ ⟩ : Γ | VΓ | wfc_cons wfΔ wfF ].
Proof.
  intro vσσ'. eapply wkSubst ; eassumption.
Qed.

Lemma consWkSubstEq {Γ Γ' Δ Ξ A A' B σ σ' a b l} {VΓ : [||-v Γ ≅ Γ']} {wfΔ : [|- Δ]}
  (VA : [Γ ||-v<l> A ≅ A' | VΓ])
  (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ])
  (ρ : Ξ ≤ Δ) wfΞ {RA : [Ξ ||-<l> A[σ]⟨ρ⟩ ≅ B]}
  (Rab : [Ξ ||-<l> a ≅ b : A[σ]⟨ρ⟩ | RA]) :
  [Ξ ||-v (a .: σ⟨ρ⟩) ≅  (b .: σ'⟨ρ⟩) : Γ ,, A | validSnoc VΓ VA | wfΞ ].
Proof.
  unshelve eapply consSubst.
  1: now eapply wkSubst.
  eapply irrLREq; tea; apply subst_wk_ren.
Qed.

Lemma liftSubst {Γ Γ' σ σ' Δ lF F F'}
  (VΓ : [||-v Γ ≅ Γ']) (wfΔ : [|- Δ])
  (VF : [Γ ||-v<lF> F ≅ F' | VΓ])
  (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ]) :
  let VΓF := validSnoc VΓ VF in
  let ρ := @wk1 _ _ _ Δ F[σ] in
  let wfΔF := wfc_cons wfΔ (escape (validTyExt VF wfΔ Vσσ')) in
  [Δ ,, F[σ] ||-v (Rel 0 .: σ ⟨ ρ ⟩) ≅ (Rel 0 .: σ' ⟨ ρ ⟩) : Γ ,, F | VΓF | wfΔF ].
Proof.
  intros; unshelve econstructor.
  + now apply wk1Subst.
  + cbv [scons var_zero]; eapply var0; unfold ρ; [|now eapply escape, VF].
    rewrite <- (wk1_ren_on Δ (F[σ]) (F[σ])), subst_wk_ren.
    apply subst_ext; intros n; reflexivity.
Qed.

Lemma liftSubst' {Γ Γ' σ σ' Δ lF F F'} {VΓ : [||-v Γ ≅ Γ' ]} {wfΔ : [|- Δ]}
  (VF : [Γ ||-v<lF> F ≅ F' | VΓ])
  (Vσ : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ]) :
  let VΓF := validSnoc VΓ VF in
  let wfΔF := wfc_cons wfΔ (escape (validTyExt VF wfΔ Vσ)) in
  [Δ ,, F[σ] ||-v up_subst_fun σ ≅ up_subst_fun σ' : Γ ,, F | VΓF | wfΔF ].
Proof.
  intros; eapply irrelevanceSubstEqExt.
  3: unshelve eapply liftSubst.
  1-2: intros [|n]; rewrite (up_subst_fun_eq (SubstFunctionLaws := FLaws) _ _);
    cbv [scons funcomp var_zero]; [apply Rel_ids|apply wk1_ren_on].
Qed.

Lemma liftSubstSym' {Γ Γ' σ σ' Δ lF F F'} {VΓ : [||-v Γ ≅ Γ' ]} {wfΔ : [|- Δ]}
  (VF : [Γ ||-v<lF> F ≅ F' | VΓ])
  (Vσ : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ]) :
  let VΓF := symValid (validSnoc VΓ VF) in
  let wfΔF := wfc_cons wfΔ (escape (validTyExt (symValidTy' VF) wfΔ (symSubst _ _ _ _ Vσ))) in
  [Δ ,, F'[σ'] ||-v up_subst_fun σ' ≅ up_subst_fun σ : Γ' ,, F' | VΓF | wfΔF ].
Proof.
  unshelve eapply irrelevanceSubst, liftSubst'; cycle 3; [now eapply symValidTy'|..]; tea.
  now eapply symSubst.
Qed.

Lemma wk1ValidTy {Γ Γ' lA A A' lF F F'} {VΓ : [||-v Γ ≅ Γ']} (VF : [Γ ||-v<lF> F ≅ F' | VΓ]) :
  [Γ ||-v<lA> A ≅ A' | VΓ] ->
  [Γ ,, F ||-v<lA> A ⟨ @wk1 _ _ _ Γ F ⟩ ≅ A' ⟨ @wk1 _ _ _ Γ' F' ⟩ | validSnoc VΓ VF ].
Proof.
  intros VA; constructor; intros * [tl hd].
  rewrite 2!wk1_subst; now eapply validTyExt.
Qed.

Lemma wk1ValidTm {Γ Γ' lA t u A A' lF F F'} {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<lF> F ≅ F' | VΓ])
  (VA : [Γ ||-v<lA> A ≅ A' | VΓ])
  (Vt : [Γ ||-v<lA> t ≅ u : A | VΓ | VA]) (ρ := @wk1 _ _ _ Γ F):
  [Γ,, F ||-v<lA> t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩ | validSnoc VΓ VF | wk1ValidTy VF VA].
Proof.
  constructor; intros ???? [] ; unfold ρ; rewrite !wk1_subst.
  now unshelve (eapply irrLREq, validTmExt ; tea; now rewrite wk1_subst).
Qed.

Lemma embValidTy@{u i j k l} {Γ Γ' l l' A A'}
    {VΓ : [VR@{i j k l}| ||-v Γ ≅ Γ']} (h : l << l')
    (VA : typeValidity@{u i j k l} Γ _ VΓ l A A' (*[Γ ||-v<l> A |VΓ]*)) :
    typeValidity@{u i j k l} Γ _ VΓ l' A A' (*[Γ ||-v<l'> A |VΓ]*).
Proof.
  constructor; intros ???? [pack]%(validTyExt VA _).
  exists pack; now eapply LR_embedding.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma embValidTyOne @{u i j k l} {Γ Γ' l A A'}
    {VΓ : [VR@{i j k l}| ||-v Γ ≅ Γ']}
    (VA : typeValidity@{u i j k l} Γ Γ' VΓ l A A' (*[Γ ||-v<l> A |VΓ]*)) :
    typeValidity@{u i j k l} Γ Γ' VΓ one A A' (*[Γ ||-v<one> A |VΓ]*).
Proof.
  destruct l; tea; now eapply (embValidTy Oi).
Defined. (* data: a witness in Type; matches and projections on it reduce *)
End Properties.
