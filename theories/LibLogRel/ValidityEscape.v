(** Escape for validity for the systems built from LogRel-Coq that
    have Σ and identity types, generic over the terms: valid contexts
    are well formed and have the identity as a valid substitution, so
    that valid types and terms are reducible and well typed; and
    validity is closed under weakening, single substitution and
    reduction.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d, from soundCtxId
    to the end. Moved here from the copies of Validity/Escape.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter, the term formers found by instance resolution, the
    identity substitution written ids, the substitution functions the
    systems' own, through LibLogRel.Syntax.SubstitutionLaws's
    SubstFunctionLaws, and the rewriting that the rows did with
    AutoSubst's asimpl and bsimpl done by the laws of LibLogRel.Syntax;
    wkValidTm, escapeValidTm and substSTm, headline theorems, are
    restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelNeutral, LibLogRel.LogRelWeakening,
    LibLogRel.LogRelReductionLemmas,
    .ValidityDef, .ValidityInduction, .ValidityIrrelevance,
    .ValidityIrrelevancePER, .ValidityProperties, Equations, Stdlib.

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
  LogRelReductionLemmas
  WhRenLaws ValidityDef ValidityInduction ValidityIrrelevance
  ValidityIrrelevancePER ValidityProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Loquat.LibLogRel.Syntax Require SubstLemmas.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Escape.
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

  (** The substitution of a term for the first variable, keeping the
      others, as the systems write it with their substitution. *)
  Local Notation "s [ t ]⇑" := (subst_fun (scons t (shift >> ids)) s)
    (at level 7, left associativity).

  (** The substitution lemmas of LibLogRel.Syntax at the systems'
      functions, so that rewriting finds them. *)
  Local Notation subst_rel :=
    (SubstLemmas.subst_rel subst_fun up_ren_fun up_subst_fun).
  Local Notation singleSubstComm :=
    (SubstLemmas.singleSubstComm subst_fun up_ren_fun up_subst_fun).
  Local Notation liftSubstComm :=
    (WeakeningSubstLemmas.liftSubstComm subst_fun up_ren_fun up_subst_fun).


Lemma soundCtxId {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) :
  ∑ wfΓ : [|- Γ], [Γ ||-v ids : Γ | VΓ | wfΓ].
Proof.
  indValid VΓ.
  - exists wfc_nil; constructor.
  - intros ????? VΓ VA [wfΓ ih].
    pose proof (RA := validTyExt VA _ ih).
    assert (hA : [Γ |- A]) by (rewrite <- subst_rel; exact (escape RA)).
    pose (wfΓA := wfc_cons wfΓ hA).
    assert (Vs : [VΓ | _ ||-v ↑ >> ids : _ | wfΓA]).
    1:{
      eapply irrelevanceSubstEqExt.
      3: eapply (wkSubst _ _ _ (@wk1 _ _ _ Γ A)), ih.
      all: intros ?; etransitivity; [exact (ren_as_subst _ _)|].
      all: etransitivity; [apply subst_var|]; cbv [funcomp].
      all: now rewrite (wk1_ren a).
    }
    exists wfΓA; exists Vs.
    rewrite <- (Rel_ids (Rel := Rel) var_zero); eapply var0; tea.
    exact (ren_as_subst _ _).
Qed.

Definition escapeValid {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) : [|-Γ] := (soundCtxId VΓ).π1.

Definition idSubst {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) : [Γ ||-v ids : Γ | VΓ | _] := (soundCtxId VΓ).π2.

Lemma redValidTy {Γ Γ' A A' l} {VΓ : [||-v Γ ≅ Γ']} (vA : [_ ||-v<l> A ≅ A' | VΓ ]) : [Γ ||-<l> A ≅ A'].
Proof. intros; instValid (idSubst VΓ); now rewrite !subst_rel in *. Qed.

Lemma redValidTm {Γ Γ' A A' l t t'} {VΓ : [||-v Γ ≅ Γ']} {VA : [_ ||-v<l> A ≅ A' | VΓ ]}
  (Vt : [Γ ||-v<l> t ≅ t' : _ | _ | VA]) :  [Γ ||-<l> t ≅ t' : _ | redValidTy VA ].
Proof. intros; instValid (idSubst VΓ); rewrite !subst_rel in *; eapply irrLREq; tea; now rewrite subst_rel. Qed.

Lemma redValidTm' {Γ Γ' A A' l t t'} {VΓ : [||-v Γ ≅ Γ']} {VA : [_ ||-v<l> A ≅ A' | VΓ ]}
  (RA : [Γ ||-<l> A ≅ A']) (Vt : [Γ ||-v<l> t ≅ t' : _ | _ | VA]) :  [Γ ||-<l> t ≅ t' : _ | RA].
Proof. now eapply irrLR, redValidTm. Qed.

Lemma wkrenSubst {Γ Δ} (ρ : Δ ≤ Γ) :
  forall {Γ' Δ'} (VΓ : [||-v Γ ≅ Γ']) (VΔ : [||-v Δ ≅ Δ'])  {Ξ σ σ'} (wfΞ : [|- Ξ]),
  [VΔ | Ξ ||-v σ ≅ σ' : _ | wfΞ] -> [VΓ | Ξ ||-v ρ >> σ ≅ ρ >> σ' : _ | wfΞ].
Proof.
  destruct ρ as [? wwk]; induction wwk.
  + intros; pose proof (invValidity VΓ) as [? h]; subst; cbn in h; subst ; constructor.
  + intros * Vσ.
    pose proof (invValidity VΔ) as (?&?&?&?&?&?&h); subst; cbn in h; subst.
    destruct Vσ as [tl hd].
    eapply irrelevanceSubstEqExt.
    3: eapply IHwwk, tl.
    - rewrite <- (scons_eta' σ) at 1; reflexivity.
    - rewrite <- (scons_eta' σ') at 1; reflexivity.
  + intros * Vσ.
    pose proof (invValidity VΔ) as (?&?&?&?&?&?&h); subst; cbn in h; subst.
    pose proof (invValidity VΓ) as (?&?&?&?&?&?&h); subst; cbn in h; subst.
    destruct Vσ as [tl hd].
    eapply irrelevanceSubstEqExt.
    1:{ rewrite <- (scons_eta' σ); cbn; unfold up_ren; rewrite scons_comp'; cbn. reflexivity. }
    1:{ rewrite <- (scons_eta' σ'); cbn; unfold up_ren; rewrite scons_comp'; cbn. reflexivity. }
    opector; [now eapply IHwwk|].
    cbn;  eapply irrLREqCum; tea.
    etransitivity; [apply (f_equal (fun t => t[_])); exact (ren_as_subst _ _)|].
    rewrite subst_comp; apply subst_ext; intros n; cbv [funcomp].
    now rewrite subst_var.
Qed.

Lemma wkValidTy {l Γ Γ' Δ Δ' A A'} (ρ : Δ ≤ Γ)
  (VΓ : [||-v Γ ≅ Γ'])
  (VΔ : [||-v Δ ≅ Δ'])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ]) :
  [Δ ||-v<l> A⟨ρ⟩ ≅ A'⟨ρ⟩ | VΔ].
Proof.
  constructor; intros; cbn; rewrite !ren_subst.
    eapply validTyExt; tea; now eapply wkrenSubst.
Qed.

Lemma wkValidTm {l Γ Γ' Δ Δ' A A' t u} (ρ : Δ ≤ Γ)
  (VΓ : [||-v Γ ≅ Γ'])
  (VΔ : [||-v Δ ≅ Δ'])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ])
  (Vt : [Γ ||-v<l> t ≅ u: A | VΓ | VA]) :
  [Δ ||-v<l> t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩ | VΔ | wkValidTy ρ VΓ VΔ VA].
Proof.
  econstructor; intros; rewrite 2!ren_subst.
  (unshelve now eapply irrLREq, validTmExt; tea; rewrite ren_subst); tea.
  now eapply wkrenSubst.
Qed.

Lemma escapeValidTy {Γ Γ' A A' l} (VΓ : [||-v Γ ≅ Γ']) : [_ ||-v<l> A ≅ A' | VΓ ] -> [Γ |- A] × [Γ |- A'] × [Γ |-  A ≅ A'].
Proof.
  intros VA;  generalize (validTyExt VA _ (idSubst VΓ)); rewrite 2!subst_rel; intros; now escape.
Qed.

Lemma escapeValidTm {Γ Γ' A A' l t t'} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' | VΓ ]) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] -> [Γ |- t : A] × [Γ |- t' : A] × [Γ |- t ≅ t' : A].
Proof.
  intros Vt; pose proof (validTmExt Vt _ (idSubst VΓ)); escape.
  rewrite !subst_rel in *. now repeat split.
Qed.

Lemma redSubstValid {Γ Γ' A A' t u l}
  (VΓ : [||-v Γ ≅ Γ'])
  (Vred : [Γ ||-v t ⤳* u : A | VΓ])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ])
  (Vu : [Γ ||-v<l> u : A | VΓ | VA]) :
  [Γ ||-v<l> t ≅ u : A | VΓ | VA].
Proof.
  constructor; intros. eapply redSubstLeftTmEq.
  1: now eapply validTmExt.
  now eapply validRed.
Qed.

Lemma substS {Γ Γ' F F' G G' t t' l} {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
  (VG : [Γ,, F ||-v<l> G ≅ G' | validSnoc VΓ VF])
  (Vt : [Γ ||-v<l> t ≅ t' : F | VΓ | VF]) :
  [Γ ||-v<l> G[t..] ≅ G'[t'..] | VΓ].
Proof.
  constructor; intros; rewrite 2!singleSubstComm.
  eapply validTyExt; tea; now eapply consValidSubst.
Qed.

Lemma substSTm {Γ Γ' F F' G G' t t' f f' l} (VΓ : [||-v Γ ≅ Γ'])
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (Vtt' : [Γ ||-v<l> t ≅ t' : F | VΓ | VF])
  (Vff' : [Γ ,, F ||-v<l> f ≅ f' : G | VΓF | VG]) :
  [Γ ||-v<l> f[t..] ≅ f'[t'..] : G[t..] | VΓ | substS VG Vtt'].
Proof.
  constructor; intros; rewrite !singleSubstComm.
  eapply irrLREq.
  1: symmetry; apply singleSubstComm.
  (unshelve now eapply validTmExt); tea.
  now eapply consValidSubst.
Qed.

Lemma substLiftS {Γ Γ' F F' G G' t t' l} (VΓ : [||-v Γ ≅ Γ'])
  (VF : [Γ ||-v<l> F ≅ F'| VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ,, F ||-v<l> G ≅ G' | VΓF])
  (VF' := wk1ValidTy VF VF)
  (Vt : [Γ,, F ||-v<l> t ≅ t' : F⟨@wk1 _ _ _ Γ F⟩ | VΓF | VF']) :
  [Γ ,, F ||-v<l> G[t]⇑ ≅ G'[t']⇑ | VΓF].
Proof.
  constructor; intros; erewrite 2! liftSubstComm.
  eapply validTyExt; tea; opector.
  1: now eapply wkrenSubst.
  now unshelve now eapply irrLREq, validTmExt; tea; rewrite ren_subst.
Qed.

End Escape.
