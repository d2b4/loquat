(** Validity of η for functions: η-expansion, and equality of
    functions that agree on a fresh variable, for the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d, from
    redtm_app_helper to the end. Moved here from the copies of
    Validity/Introductions/Eta.v in MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms made a parameter and the term formers found by
    instance resolution, the lifting of substitutions the systems' own,
    through SubstFunctionLaws; etaValid, a headline theorem, is restated
    in the rows.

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
    .WellTypedForms, .ValidityIntroLambda, Equations, Stdlib.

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
  ValidityIntroApplication ValidityIntroVar WellTypedForms
  ValidityIntroLambda.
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

Section Eta.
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
  Local Notation shift_up_eq :=
    (SubstLemmas.shift_up_eq subst_fun up_ren_fun up_subst_fun).

  (** The law of the systems' lifting of substitutions, with the
      function given, so that rewriting finds it. *)
  Local Definition up_subst_fun_eq' :=
    up_subst_fun_eq (up_subst_fun := up_subst_fun).

  (** Renaming by a well-formed weakening is a substitution. *)
  Local Lemma ren_wk_subst {Γ Δ : list term} (ρ : Γ ≤ Δ) (t : term) :
    t⟨ρ⟩ = t[ρ >> ids].
  Proof. exact (ren_as_subst _ t). Qed.

  (** The first variable under a lifted substitution. *)
  Local Lemma Rel0_up_subst σ : (Rel 0)[up_subst_fun σ] = Rel 0.
  Proof.
    now rewrite (@Rel_subst _ _ _ _ _ _ _ PLaws), up_subst_fun_eq', (Rel_ids (PLaws := PLaws)).
  Qed.

  (** η-expansion, as the systems write it. *)
  Local Notation "'eta_expand' f" := (App f⟨↑⟩ (Rel 0))
    (at level 40, only parsing).

Section LambdaEta.
Context {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma redtm_app_helper {Δ Δ' f nf a σ} (ρ : Δ' ≤ Δ) :
  [|- Δ'] ->
  [Δ |- f[σ] ⤳* nf : Prod F[σ] G[up_subst_fun σ]] ->
  [Δ' |- a : F[σ]⟨ρ⟩] ->
  [Δ' |- App f[σ]⟨ρ⟩ a ⤳* App nf⟨ρ⟩ a : G[up_subst_fun σ][a .: ρ >> ids]].
Proof.
  intros hred htya.
  rewrite eq_subst_3; eapply redtm_app; tea.
  eapply redtm_meta_conv; [now eapply redtm_wk| | reflexivity].
  now rewrite <-wk_prod, eq_upren.
Qed.

Lemma ηeqEqTermNf {σ Δ f} (ρ := @wk1 _ _ _ Γ F)
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠ0 : [Δ ||-<l> Prod F[σ] G[up_subst_fun σ] ≅ Prod F'[σ] G'[up_subst_fun σ]])
  (RΠFG := normRedΠ RΠ0)
  (RGσ : [Δ ,, F[σ] ||-<l> G[up_subst_fun σ]])
  (Rf : [Δ ||-<l> f[σ] : Prod F[σ] G[up_subst_fun σ] | LRPi' RΠFG ]) :
  [RGσ | Δ ,, F[σ] ||- (App f⟨ρ⟩ (Rel 0))[up_subst_fun σ]
    ≅ App Rf.(PiRedTmEq.redR).(PiRedTmEq.nf)⟨↑⟩ (Rel 0) : G[up_subst_fun σ]].
Proof.
  refold.
  pose (VσUp :=  liftSubst' VF Vσ).
  instValid Vσ; instValid VσUp; escape.
  assert (wfΔF : [|- Δ,, F[σ]]) by gen_typing.
  unshelve epose proof (r := PiRedTmEq.eqApp Rf (@wk1 _ _ _ Δ F[σ]) wfΔF (var0 _ _ _)); tea.
  1: now rewrite wk1_ren_on.
  eapply (irrLREq (A := G[up_subst_fun σ][Rel 0 .: @wk1 _ _ _ Δ F[σ] >> ids]));
    [now rewrite Rel_ids, var0_wk1_id|].
  eapply redSubstLeftTmEq.
  + erewrite <- wk1_ren_on; now eapply irrLREq.
  + clear r; destruct Rf.(PiRedTmEq.redL) as [? [? hred] ?]; cbn -[wk1] in *.
    rewrite App_subst, Rel0_up_subst.
    replace f⟨ρ⟩[up_subst_fun σ] with f[σ]⟨@wk1 _ _ _ Δ F[σ]⟩.
    eapply redtm_app_helper; tea.
    1: rewrite wk1_ren_on; now eapply ty_var0.
    unfold ρ; now rewrite 2!wk1_ren_on, shift_up_eq.
    Unshelve. 2: now rewrite ?Rel_ids, ?var0_wk1_id.
Qed.

Lemma ηeqEqTermConvNf {σ Δ f} (ρ := @wk1 _ _ _ Γ F)
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠ0 : [Δ ||-<l> Prod F[σ] G[up_subst_fun σ] ≅ Prod F'[σ] G'[up_subst_fun σ]])
  (RΠFG := normRedΠ RΠ0)
  (Rf : [Δ ||-<l> f[σ] : Prod F[σ] G[up_subst_fun σ] | LRPi' RΠFG ]) :
  [Δ ,, F[σ] |- (App f⟨ρ⟩ (Rel 0))[up_subst_fun σ]
    ≅ App Rf.(PiRedTmEq.redR).(PiRedTmEq.nf)⟨↑⟩ (Rel 0) : G[up_subst_fun σ]].
Proof.
  refold.
  pose (VσUp :=  liftSubst' VF Vσ); instValid VσUp.
  eapply escapeEqTerm, (ηeqEqTermNf wfΔ Vσ RΠ0 (lrefl RVG) Rf).
Qed.

Lemma ηeqEqTerm {σ Δ f g} (ρ := @wk1 _ _ _ Γ F)
  (Vfg : [Γ ,, F ||-v<l> App f⟨ρ⟩ (Rel 0) ≅ App g⟨ρ⟩ (Rel 0) : G | VΓF | VG ])
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠFG := validTyExt VΠFG wfΔ Vσ)
  (Rf : [Δ ||-<l> f[σ] : (Prod F G)[σ] | RΠFG ])
  (Rg : [Δ ||-<l> g[σ] : (Prod F G)[σ] | RΠFG ]) :
  [Δ ||-<l> f[σ] ≅ g[σ] : (Prod F G)[σ] | RΠFG ].
Proof.
  pose proof RΠFG as RΠ0; rewrite 2!subst_prod in RΠ0.
  set (RΠ := normRedΠ RΠ0).
  apply (irrLREq _ (LRPi' RΠ) (subst_prod _ _ _)) in Rf, Rg.
  enough [Δ ||-<l> f[σ] ≅ g[σ] : _ | LRPi' RΠ ]
    by (eapply irrLREq; tea; now rewrite subst_prod).
  pose (Rf0 := Rf.(PiRedTmEq.redR)); pose (Rg0 := Rg.(PiRedTmEq.redR)).
  exists Rf0 Rg0.
  - cbn; pose (VσUp := liftSubst' VF Vσ).
    instValid Vσ; instValid VσUp; escape.
    eapply convtm_eta; tea.
    2,4: eapply isLRFun_isWfFun, PiRedTmEq.isfun.
    + destruct Rf0; cbn in *; gen_typing.
    + destruct Rg0; cbn in *; gen_typing.
    + etransitivity ; [symmetry| etransitivity]; tea; eapply (ηeqEqTermConvNf wfΔ Vσ).
  - cbn; intros ??? ρ' h ha.
    epose (Vν := consWkSubstEq VF Vσ ρ' h (lrefl ha)); instValid Vν.
    assert (eq : forall t a, t⟨ρ⟩[a .: σ⟨ρ'⟩] = t[σ]⟨ρ'⟩)
      by (intros; unfold ρ; rewrite wk1_ren_on, eq_substren, ren_as_subst, subst_comp;
        apply subst_ext; intros n; cbv [funcomp shift]; now rewrite subst_var).
    cbn in RVfg; rewrite 2!App_subst, Rel_subst, 2!eq in RVfg.
    etransitivity; [| etransitivity].
    + symmetry; eapply redSubstLeftTmEq.
      1: pose proof (urefl (PiRedTmEq.eqApp Rf ρ' h (lrefl ha))); now eapply irrLREq.
      eapply redtm_app_helper; tea; [| now escape].
      now destruct (PiRedTmEq.redR Rf) as [? []].
    + eapply irrLREq; tea; now rewrite ValidityIntroPoly.eq_subst_2.
    + eapply redSubstLeftTmEq.
      1: pose proof (rg := PiRedTmEq.eqApp Rg ρ' h ha); now eapply irrLREq.
      eapply redtm_app_helper; tea; [| now escape].
      now destruct (PiRedTmEq.redL Rg) as [? []].
Qed.

Lemma etaeqValid {f g} (ρ := @wk1 _ _ _ Γ F)
  (Vf : [Γ ||-v<l> f : Prod F G | VΓ | VΠFG ])
  (Vg : [Γ ||-v<l> g : Prod F G | VΓ | VΠFG ])
  (Vfg : [Γ ,, F ||-v<l> App f⟨ρ⟩ (Rel 0) ≅ App g⟨ρ⟩ (Rel 0) : G | VΓF | VG ]) :
  [Γ ||-v<l> f ≅ g : Prod F G | VΓ | VΠFG].
Proof.
  constructor; intros ???? Vσ; instValid Vσ; instValid (lrefl Vσ).
  etransitivity.
  + eapply irrLREq; [reflexivity|];eapply ηeqEqTerm; tea.
  + now eapply irrLREq.
Qed.

Lemma etaExpandValid {f} (ρ := @wk1 _ _ _ Γ F)
  (Vf : [Γ ||-v<l> f : Prod F G | VΓ | VΠFG ]) :
  [Γ ,, F ||-v<l> eta_expand f : G | VΓF | VG].
Proof.
  assert (VΠ' : [Γ ,, F ||-v<l> Prod F⟨ρ⟩ G⟨wk_up F ρ⟩
      ≅ Prod F'⟨ρ⟩ G'⟨wk_up F' ρ⟩ | VΓF])
    by (rewrite 2!wk_prod; now eapply wkValidTy).
  assert (Vf' : [Γ ,, F ||-v<l> f⟨ρ⟩ : Prod F⟨ρ⟩ G⟨wk_up F ρ⟩ | VΓF | VΠ'])
    by (eapply irrValidTmRfl; [|exact (wkValidTm ρ VΓ VΓF VΠFG Vf)];
        now rewrite wk_prod).
  assert (Vx : [Γ ,, F ||-v<l> Rel 0 : F⟨ρ⟩ | VΓF | validΠdom VΠ'])
    by (pose (var0Valid _ VF); now eapply irrValidTmRfl).
  eapply irrValidTmRfl; cycle 1.
  + rewrite <-(wk1_ren_on Γ F f); exact (appcongValid Vf' Vx).
  + unfold ρ; now rewrite <-subst1_ren_wk_up, (Rel_ids (PLaws := PLaws)),
      var0_wk1_id.
Qed.

End LambdaEta.

Section EtaValid.
Context {Γ F G l}
  {VΓ : [||-v Γ]}
  (VF : [Γ ||-v<l> F | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma etaValid {f} (ρ := @wk1 _ _ _ Γ F)
  (Vf : [Γ ||-v<l> f : Prod F G | VΓ | VΠFG ]) :
  [Γ ||-v<l> (Lam F (eta_expand f)) ≅ f : Prod F G | VΓ | VΠFG].
Proof.
  assert (VF' : [Γ ,, F ||-v<l> F⟨ρ⟩ | VΓF]) by now eapply wkValidTy.
  assert (VG' : [Γ ,, F ,, F⟨ρ⟩ ||-v<l> G⟨wk_up F ρ⟩ | validSnoc VΓF VF'])
    by now eapply wkValidTy.
  assert (Vf' : [Γ ,, F ||-v<l> f⟨ρ⟩ : Prod F⟨ρ⟩ G⟨wk_up F ρ⟩ | VΓF
      | PiValid VΓF VF' VG'])
    by (eapply irrValidTmRfl; [|exact (wkValidTm ρ VΓ VΓF VΠFG Vf)];
        now rewrite wk_prod).
  assert (Vx : [Γ ,, F ||-v<l> Rel 0 : F⟨ρ⟩ | VΓF | VF'])
    by (pose (var0Valid _ VF); now eapply irrValidTmRfl).
  eapply etaeqValid; tea.
  1: now eapply lamValid, etaExpandValid.
  pose proof (x := betaValid VF' VG' (etaExpandValid VF' VG' Vf') Vx).
  assert (eλ : (Lam F (eta_expand f))⟨ρ⟩ = Lam F⟨ρ⟩ (eta_expand f⟨ρ⟩)).
  { rewrite (ren_wk_subst ρ (Lam _ _)), subst_lam, App_subst, shift_up_eq,
      Rel0_up_subst, <-2!ren_wk_subst; reflexivity. }
  fold ρ; rewrite eλ.
  rewrite App_subst, shift_subst1, (@Rel_subst _ _ _ _ _ _ _ PLaws) in x.
  eapply irrValidTmRfl; [|exact x].
  unfold ρ; now rewrite <-subst1_ren_wk_up, (Rel_ids (PLaws := PLaws)),
    var0_wk1_id.
Qed.

End EtaValid.

End Eta.
