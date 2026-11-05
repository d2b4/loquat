(** Validity of abstraction, of its congruence and of β-reduction, for
    the systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d, up to
    betaValid; upstream's equations consWkEq' and singleSubst_subst_eq
    are used as they are stated in LibLogRel.ValidityIntroPoly
    (eq_subst_2) and LibLogRel.Syntax.SubstLemmas (singleSubstComm'),
    and its unused consWkEq and singleSubst_subst_eq' are left out. Moved
    here from the copies of Validity/Introductions/Lambda.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the term formers found by instance resolution, the substitution
    functions the systems' own, through SubstFunctionLaws; lamValid and
    betaValid, headline theorems, are restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelNeutral, LibLogRel.LogRelWeakening,
    LibLogRel.LogRelReductionLemmas, .LogRelInstKripke,
    .LogRelNormalRed, .LogRelIntroUniverse, .LogRelIntroPoly,
    .LogRelIntroPi, .LogRelIntroApplication, .PERTacticsUF, .PERTactics,
    .ValidityDef, .ValidityInduction, .ValidityIrrelevance,
    .ValidityIrrelevancePER, .ValidityProperties, .ValidityEscape,
    .ValidityTactics, .ValidityIntroUniverse, .ValidityIntroPoly,
    .ValidityIntroPi, .ValidityIntroApplication, .ValidityIntroVar,
    .WellTypedForms, Equations, Stdlib.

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
  ValidityIrrelevancePER ValidityProperties ValidityEscape
  LogRelInstKripke LogRelNormalRed LogRelIntroUniverse LogRelIntroPoly
  LogRelIntroPi LogRelIntroApplication PERTacticsUF PERTactics ValidityTactics
  ValidityIntroUniverse ValidityIntroPoly ValidityIntroPi
  ValidityIntroApplication ValidityIntroVar WellTypedForms.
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

Section LambdaValid.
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
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perSubst.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

  (** The substitution lemmas of LibLogRel.Syntax at the systems'
      functions, so that rewriting finds them. *)
  Local Notation subst_prod :=
    (PiLaws.subst_prod subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_lam :=
    (PiLaws.subst_lam subst_fun up_ren_fun up_subst_fun).
  Local Notation singleSubstComm' :=
    (SubstLemmas.singleSubstComm' subst_fun up_ren_fun up_subst_fun).
  Local Notation up_single_subst :=
    (SubstLemmas.up_single_subst subst_fun up_ren_fun up_subst_fun).

  (** The law of the systems' lifting of substitutions, with the
      function given, so that rewriting finds it. *)
  Local Definition up_subst_fun_eq' :=
    up_subst_fun_eq (up_subst_fun := up_subst_fun).

  (** Renaming by a well-formed weakening is a substitution. *)
  Local Lemma ren_wk_subst {Γ Δ : list term} (ρ : Γ ≤ Δ) (t : term) :
    t⟨ρ⟩ = t[ρ >> ids].
  Proof. exact (ren_as_subst _ t). Qed.

  (** A substitution renamed by a well-formed weakening, at a variable,
      is the renamed term. *)
  Local Lemma ren_wk_subst_at {Γ Δ : list term} (ρ : Γ ≤ Δ)
    (σ : nat -> term) n :
    (σ⟨ρ⟩ : nat -> term) n = ((σ n)⟨ρ⟩ : term).
  Proof. reflexivity. Qed.

  (** Turns every renaming into a substitution and composes the
      substitutions, then compares them at each variable. *)
  Local Ltac subst_step :=
    rewrite ?ren_wk_subst_at, ?ren_wk_subst, ?ren_as_subst, ?subst_comp;
    first
      [ reflexivity
      | apply subst_ext; intros [|?];
        repeat progress (cbv [funcomp shift]; cbn;
          rewrite ?subst_var, ?up_subst_fun_eq') ].

  Local Ltac subst_pointwise :=
    subst_step; try subst_step; try subst_step; try reflexivity.

Lemma isLRFun_isWfFun
  {l Γ F F' G G' t} (RΠFG : [Γ ||-< l > Prod F G ≅ Prod F' G'])
  (Rt : isLRFun (Lam := Lam) (normRedΠ RΠFG) t)
  : isWfFun (Lam := Lam) Γ F G t.
Proof.
  assert (wfΓ: [|- Γ]) by (escape ; gen_typing).
  destruct Rt as [?? wtA convtyA eqt|]; cbn in *.
  2: now constructor.
  epose proof (instKripkeFamTm wfΓ eqt).
  escape; now constructor.
Qed.

Lemma irrPiRedTm {l l1 l2 Γ A1 A2 B1 B2} {t}
  (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2]) :
  [Γ ||-<l> A1 ≅ A2] -> PiRedTm (Lam := Lam) ΠA1 t ->
  PiRedTm (Lam := Lam) ΠA2 t.
Proof.
  intros RA Rt; exists Rt.(PiRedTmEq.nf); destruct Rt;
  pose proof (invLREqL_whred (LRPi' ΠA1) RA) as i; invLRHead i;
  destruct i as (R&[? e1 e2]); subst; cbn in e1,e2;
  pose proof (whredty_det (whredtyR R) (whredtyL ΠA2)) as e; cbn in e;
  apply Prod_inj in e as [e3 e4].
  all: assert [Γ |- PiRedTyPack.outTy ΠA1 ≅ PiRedTyPack.outTy ΠA2 ]
  by (cbn; rewrite <-e1,<-e2,<-e3,<-e4; apply R.(ParamRedTy.eq)).
  all: assert [Γ |- PiRedTyPack.domL ΠA1 ≅ PiRedTyPack.domL ΠA2 ]
  by (cbn; rewrite <-e1,<-e3; apply R.(ParamRedTy.eqdom)).
  1: now eapply redtmwf_conv.
  destruct isfun as [???? app|]; constructor; tea.
  3: now eapply convneu_conv.
  1: etransitivity ; tea; cbn; now symmetry.
  intros; eapply irrLRCum; [|eapply app].
  rewrite <-e2,<-e4; eapply R.(PolyRed.posRed), lrefl, irrLRCum; tea.
  rewrite <-e3; symmetry; now eapply R.(PolyRed.shpRed).
  Unshelve.
  2: now eapply irrLRCum; tea; symmetry; rewrite <-e1,<-e3; eapply R.(PolyRed.shpRed).
  all: tea.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma lamPiRedTm
  {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF]}
  {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> Prod F[σ] G[up_subst_fun σ] ≅ Prod F'[σ'] G'[up_subst_fun σ']])
  (R := normRedΠ R0)
  : PiRedTm (Lam := Lam) R (Lam F t)[σ].
Proof.
  exists (Lam F[σ] t[up_subst_fun σ]);
  instValid (liftSubst' VF  Vσσ'); instValid Vσσ'; escape.
  1: rewrite subst_lam; eapply redtmwf_refl; cbn; now eapply ty_lam.
  constructor; tea; [now eapply lrefl|].
  intros; rewrite 2!eq_subst_2.
  pose (Vaσ := consWkSubstEq VF (lrefl Vσσ') ρ h ha).
  eapply irrLREq.
  2: now unshelve eapply (validTmExt (lrefl Vtt')).
  cbn; now rewrite eq_subst_2.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma lamPiRedTm'
  {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF]}
  (VΠFG := PiValid VΓ VF VG)
  {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> Prod F[σ] G[up_subst_fun σ] ≅ Prod F'[σ'] G'[up_subst_fun σ']])
  (R := normRedΠ R0)
  : PiRedTm (Lam := Lam) R (Lam F' t')[σ'].
Proof.
  eapply irrPiRedTm; [|eapply lamPiRedTm]; refold.
  + symmetry; rewrite <-2!subst_prod; now eapply validTyExt.
  + now eapply symValidTm.
  + now eapply symSubst.
  Unshelve. 1-3: irrValid.
  1: now symmetry.
  tea.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma eq_subst_3 {Γ Δ} t a (ρ : Γ ≤ Δ) σ :
  t[up_subst_fun σ][a .: ρ >> ids] = t[up_subst_fun σ⟨ρ⟩][a..].
Proof. subst_pointwise. Qed.

Lemma eq_upren {Γ Δ A} t σ (ρ : Γ ≤ Δ) :
  t[up_subst_fun σ]⟨wk_up A ρ⟩ = t[up_subst_fun σ⟨ρ⟩].
Proof. subst_pointwise. Qed.

Lemma eq_substren {Γ Δ} t σ (ρ : Γ ≤ Δ) : t[σ]⟨ρ⟩ = t[σ⟨ρ⟩].
Proof. subst_pointwise. Qed.

Context {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma lamCongValid {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> Lam F t ≅ Lam F' t' : Prod F G | VΓ | VΠFG ].
Proof.
  constructor; intros.
  pose proof (validTyExt VΠFG wfΔ Vσσ') as RΠ0; rewrite 2!subst_prod in RΠ0.
  eapply (irrLREq (LRPi' (normRedΠ RΠ0))); [now rewrite subst_prod|].
  exists (lamPiRedTm Vtt' Vσσ' _)  (lamPiRedTm' Vtt' Vσσ' _); cbn; refold.
  + pose proof (Vuσ := liftSubst' VF Vσσ').
    pose proof (Vuσ' := liftSubstSym' VF Vσσ').
    pose proof (symValidTm' Vtt'); pose proof (symValidTy' VG).
    instValid Vσσ'; instValid Vuσ'; instValid Vuσ; escape.
    eapply lambda_cong; tea; now symmetry.
  + cbn; intros; rewrite <-2!wk_lam.
    set (RF := PolyRed.shpRed _ _ _) in hab.
    pose proof (Vσρ := wkSubst VΓ wfΔ h ρ Vσσ').
    pose proof (symValidTm' Vtt').
    instValid Vσρ; instValid (liftSubst' VF Vσρ); instValid (liftSubstSym' VF Vσρ).
    instValid (consWkSubstEq VF Vσσ' ρ h hab).
    escape. eapply irrLREq.
    1: now rewrite eq_subst_3.
    eapply redSubstTmEq; cycle 1.
    * eapply redtm_beta; tea.
      now rewrite eq_upren, eq_substren.
    * eapply redtm_beta.
      1,3: rewrite eq_substren; tea.
      1: eapply ty_conv; tea; cbn; now rewrite eq_substren.
      now rewrite eq_upren, eq_substren.
      Unshelve. now rewrite 2!up_single_subst.
    * rewrite !eq_upren; eapply (irrLREq RVG0); [now rewrite up_single_subst|].
      rewrite !up_single_subst; eapply irrLREq; [reflexivity|exact RVtt'0].
Qed.

Lemma lamValid {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> Lam F t : Prod F G | VΓ | VΠFG ].
Proof.
  now eapply lrefl, lamCongValid.
Qed.

Lemma betaValid {t t' a a'} (Vt : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  (Va : [Γ ||-v<l> a ≅ a' : F | VΓ | VF]) :
  [Γ ||-v<l> App (Lam F t) a ≅ t[a..] : G[a..] | VΓ | substS VG Va].
Proof.
  eapply redSubstValid.
  2: now eapply lrefl, substSTm.
  constructor; intros; cbn.
  rewrite App_subst, subst_lam, 2!singleSubstComm'.
  instValid (lrefl Vσσ').
  instValid (liftSubst' VF (lrefl Vσσ')).
  escape; now eapply redtm_beta.
Qed.

End LambdaValid.
