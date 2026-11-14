(** The Π and Σ cases of the transitivity of the Prop-valued logical
    relations of D3 and D5, generic over the terms: the data of two
    such types composed, and their term relations composed, given the
    facts about the relations of their domains and codomains that the
    induction provides.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    transPolyRed, transΠ, transLRΠ, transΣ and transLRΣ, whose factor
    lemma is here the reflexivity of the domain's relation on the left
    and the equivalence of the two domains' relations. Moved here from
    the copies of D3's LogicalRelation/TransitivityParam.v in
    MLTTUniverses and MLTTTarget, with the terms made a parameter and
    the weak-head normal forms reached through the classes WhRedLaws
    and WhTermLaws (LibLogRel.GenericDeterminism).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties GenericDeterminism
  LogRelPreludeProp LogRelPiProp LogRelSigProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

Section TransitivityParam.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType whne : term -> Type} {red : term -> term -> Set}
    (* in Set, where the systems' instances of the universe polymorphic
       class WhTermLaws are *)
    {whnf : term -> Set}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Refl : HasRefl term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WhRedLaws isType whnf whne red} `{!WhTermLaws whnf}.

  Local Notation isLRFunProp := (isLRFunProp (Lam := Lam)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation isLRPairProp := (isLRPairProp (Pair := Pair)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  (** Typed reductions of one term to weak-head normal forms reach the
      same one. *)
  Lemma redtmwf_whnf_det {Γ t u u' A A'} : whnf u -> whnf u' ->
    [Γ |- t :⤳*: u : A] -> [Γ |- t :⤳*: u' : A'] -> u = u'.
  Proof.
    intros w w' [_ r] [_ r'].
    exact (red_whnf_det w w' (redtm_sound r) (redtm_sound r')).
  Qed.

  Definition ParamRedTy_trans {T Γ A B C} (P : ParamRedTy T Γ A B)
    (P' : ParamRedTy T Γ B C) (eD : domL P' = domR P) (eC : codL P' = codR P) :
    ParamRedTy T Γ A C.
  Proof.
    refine {| domL := domL P ; domR := domR P' ; codL := codL P ;
      codR := codR P' ; redL := redL _ _ _ _ P ; redR := redR _ _ _ _ P' ;
      domTyL := domTyL _ _ _ _ P ; codTyL := codTyL _ _ _ _ P ;
      domTyR := domTyR _ _ _ _ P' ; codTyR := codTyR _ _ _ _ P' ;
      eqdom := _ ; eq := _ |}.
    - etransitivity; [apply eqdom|rewrite <- eD; apply eqdom].
    - etransitivity; [apply eq|rewrite <- eD, <- eC; apply eq].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  (** What the induction gives about the relations [RA], [RB] of the
      first type's parts and [RA'], [RB'] of the second's: the domains'
      relations are equivalent, the first is reflexive on the left, and
      they compose; the codomains' relations are equivalent at related
      terms, the first does not depend on its second index, and they
      compose. *)
  Record ParamTrans {Γ} (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) : Prop := {
    pt_dom_equiv : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ) ;
    pt_dom_refl : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b -> RA Δ ρ a a ;
    pt_dom_trans : forall Δ (ρ : Δ ≤ Γ) a b c, [|- Δ] ->
      RA Δ ρ a b -> RA' Δ ρ b c -> RA Δ ρ a c ;
    pt_cod_equiv : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b) ;
    pt_cod_irrel : forall Δ (ρ : Δ ≤ Γ) a b b', [|- Δ] ->
      RA Δ ρ a b -> RA Δ ρ a b' -> RelEquiv (RB Δ ρ a b) (RB Δ ρ a b') ;
    pt_cod_trans : forall Δ (ρ : Δ ≤ Γ) a b c x y z, [|- Δ] ->
      RA Δ ρ a b -> RA' Δ ρ b c -> RB Δ ρ a b x y -> RB' Δ ρ b c y z ->
      RB Δ ρ a b x z ;
  }.

  Section Param.
    Context {T Γ A B C} (P : ParamRedTy T Γ A B) (P' : ParamRedTy T Γ B C)
      (eD : domL P' = domR P) (eC : codL P' = codR P).

    Lemma outTy_trans_conv : [Γ |- outTy P' ≅ outTy P].
    Proof. unfold outTy; rewrite eD, eC; symmetry; apply eq. Qed.

    Lemma domL_trans_conv {A'} : [Γ |- domL P' ≅ A'] -> [Γ |- domL P ≅ A'].
    Proof. intros h; etransitivity; [apply eqdom|rewrite <- eD; exact h]. Qed.

  End Param.

  (** ** Dependent products *)

  Lemma isLRFunProp_whnf {Γ A B} {ΠA : ParamRedTy Prod Γ A B} {RA RB f} :
    isLRFunProp ΠA RA RB f -> inhabited (whnf f).
  Proof.
    intros [|? hf]; constructor; [apply whnf_Lam|].
    apply whnf_of_whne; exact (convneu_whne hf).
  Qed.

  Section Pi.
    Context {Γ A B C} (ΠA : ParamRedTy Prod Γ A B) (ΠB : ParamRedTy Prod Γ B C)
      (eD : domL ΠB = domR ΠA) (eC : codL ΠB = codR ΠA)
      (RA RA' : DomRel Γ) (RB RB' : CodRel Γ)
      (hP : ParamTrans RA RA' RB RB').

    Let ΠAC := ParamRedTy_trans ΠA ΠB eD eC.

    Lemma isLRFun_trans_l {f} : isLRFunProp ΠA RA RB f -> isLRFunProp ΠAC RA RB f.
    Proof. intros [|]; constructor; assumption. Qed.

    Lemma isLRFun_trans_r {f} : isLRFunProp ΠB RA' RB' f -> isLRFunProp ΠAC RA RB f.
    Proof.
      intros [A' t hA' hc hbody|f' hf].
      - constructor; [exact hA'|exact (domL_trans_conv ΠA ΠB eD hc)|].
        intros Δ a b ρ hΔ hab; apply (pt_cod_equiv _ _ _ _ hP); [exact hΔ|exact hab|].
        apply hbody; [exact hΔ|]; apply (pt_dom_equiv _ _ _ _ hP); assumption.
      - constructor; eapply convneu_conv;
          [exact hf|exact (outTy_trans_conv ΠA ΠB eD eC)].
    Qed.

    Lemma PiRedTmEq_trans {t u v} :
      PiRedTmEq ΠA RA RB t u -> PiRedTmEq ΠB RA' RB' u v ->
      PiRedTmEq ΠAC RA RB t v.
    Proof.
      pose proof (outTy_trans_conv ΠA ΠB eD eC) as hconv.
      intros [nfL nfR rt ru funL funR htu happ]
        [nfL' nfR' ru' rv funL' funR' huv happ'].
      assert (e : nfR = nfL').
      { destruct (isLRFunProp_whnf funR) as [w]; destruct (isLRFunProp_whnf funL') as [w'].
        exact (redtmwf_whnf_det w w' ru ru'). }
      subst; apply Build_PiRedTmEq with (nfL := nfL) (nfR := nfR').
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - apply isLRFun_trans_l; exact funL.
      - apply isLRFun_trans_r; exact funR'.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - intros Δ a b ρ hΔ hab.
        pose proof (pt_dom_refl _ _ _ _ hP Δ ρ a b hΔ hab) as haa.
        apply (pt_cod_irrel _ _ _ _ hP Δ ρ a a b hΔ haa hab).
        eapply (pt_cod_trans _ _ _ _ hP); [exact hΔ|exact haa| |apply happ;
          [exact hΔ|exact haa]|apply happ'; [exact hΔ|]].
        all: apply (pt_dom_equiv _ _ _ _ hP); assumption.
    Qed.

  End Pi.

  (** ** Dependent sums *)

  Lemma isLRPairProp_whnf {Γ A B} {ΣA : ParamRedTy Sig Γ A B} {RA RB p} :
    isLRPairProp ΣA RA RB p -> inhabited (whnf p).
  Proof.
    intros [|? hp]; constructor; [apply whnf_Pair|].
    apply whnf_of_whne; exact (convneu_whne hp).
  Qed.

  Section Sig.
    Context {Γ A B C} (ΣA : ParamRedTy Sig Γ A B) (ΣB : ParamRedTy Sig Γ B C)
      (eD : domL ΣB = domR ΣA) (eC : codL ΣB = codR ΣA)
      (RA RA' : DomRel Γ) (RB RB' : CodRel Γ)
      (hP : ParamTrans RA RA' RB RB')
      (hcod : forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
        inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]])).

    Let ΣAC := ParamRedTy_trans ΣA ΣB eD eC.

    Lemma isLRPair_trans_l {p} : isLRPairProp ΣA RA RB p -> isLRPairProp ΣAC RA RB p.
    Proof. intros [|]; constructor; assumption. Qed.

    Lemma isLRPair_trans_r {p} : isLRPairProp ΣB RA' RB' p -> isLRPairProp ΣAC RA RB p.
    Proof.
      intros [A' B' a b hA' hc hB' hcc ha hb|p' hp].
      - assert (ha' : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩)
          by (intros Δ ρ hΔ; apply (pt_dom_equiv _ _ _ _ hP); [exact hΔ|];
            apply ha; exact hΔ).
        destruct (hcod a ha') as [hab].
        constructor; [exact hA'|exact (domL_trans_conv ΣA ΣB eD hc)|exact hB'
          | |exact ha'|].
        + cbn; etransitivity; [exact hab|rewrite <- eC; exact hcc].
        + intros Δ ρ hΔ; apply (pt_cod_equiv _ _ _ _ hP); [exact hΔ|apply ha'; exact hΔ|].
          apply hb; exact hΔ.
      - constructor; eapply convneu_conv;
          [exact hp|exact (outTy_trans_conv ΣA ΣB eD eC)].
    Qed.

    Lemma SigRedTmEq_trans {t u v} :
      SigRedTmEq ΣA RA RB t u -> SigRedTmEq ΣB RA' RB' u v ->
      SigRedTmEq ΣAC RA RB t v.
    Proof.
      pose proof (outTy_trans_conv ΣA ΣB eD eC) as hconv.
      intros [nfL nfR rt ru pairL pairR htu hfst hsnd]
        [nfL' nfR' ru' rv pairL' pairR' huv hfst' hsnd'].
      assert (e : nfR = nfL').
      { destruct (isLRPairProp_whnf pairR) as [w]; destruct (isLRPairProp_whnf pairL') as [w'].
        exact (redtmwf_whnf_det w w' ru ru'). }
      subst; apply Build_SigRedTmEq with (nfL := nfL) (nfR := nfR').
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - apply isLRPair_trans_l; exact pairL.
      - apply isLRPair_trans_r; exact pairR'.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - intros Δ ρ hΔ; eapply (pt_dom_trans _ _ _ _ hP); [exact hΔ| |].
        + apply hfst; exact hΔ.
        + apply hfst'; exact hΔ.
      - intros Δ ρ hΔ.
        pose proof (hfst Δ ρ hΔ) as h1; pose proof (hfst' Δ ρ hΔ) as h2.
        apply (pt_cod_irrel _ _ _ _ hP Δ ρ _ _ _ hΔ h1
          (pt_dom_trans _ _ _ _ hP Δ ρ _ _ _ hΔ h1 h2)).
        eapply (pt_cod_trans _ _ _ _ hP); [exact hΔ|exact h1|exact h2| |].
        + apply hsnd; exact hΔ.
        + apply hsnd'; exact hΔ.
    Qed.

  End Sig.

End TransitivityParam.
