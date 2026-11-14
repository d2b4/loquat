(** The Π and Σ cases of the symmetry of the Prop-valued logical
    relations of D3 and D5, generic over the terms: the data with its
    two sides swapped, and the relations of the domain and codomain and
    the term relations flipped, transported to the swapped data.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, its
    symParamRedTy, symIsLRFun, symPiRedTmEq, symIsLRPair and
    symSigRedTmEq, with the relations of the domain and codomain flipped
    in place of their reducibility proofs. Moved here from the copies
    of D3's LogicalRelation/SymmetryCases.v in MLTTUniverses and
    MLTTTarget, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties LogRelPiProp LogRelSigProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

Section SymmetryParam.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {whne : term -> Type} {red : term -> term -> Set}
    {Prod Lam App : term -> term -> term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation isLRFunProp := (isLRFunProp (Lam := Lam)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation isLRPairProp := (isLRPairProp (Pair := Pair)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  (** ** Dependent products and sums *)

  Definition ParamRedTy_sym {T Γ A B} (P : ParamRedTy T Γ A B) :
    ParamRedTy T Γ B A :=
    {| domL := domR P ; domR := domL P ; codL := codR P ; codR := codL P ;
       redL := redR _ _ _ _ P ; redR := redL _ _ _ _ P ;
       domTyL := domTyR _ _ _ _ P ; codTyL := codTyR _ _ _ _ P ;
       domTyR := domTyL _ _ _ _ P ; codTyR := codTyL _ _ _ _ P ;
       eqdom := symmetry (eqdom _ _ _ _ P) ; eq := symmetry (eq _ _ _ _ P) |}.

  (** The flipped relations of the domain and of the codomain. *)
  Definition DomRel_sym {Γ} (RA : DomRel Γ) : DomRel Γ :=
    fun Δ ρ a b => RA Δ ρ b a.

  Definition CodRel_sym {Γ} (RB : CodRel Γ) : CodRel Γ :=
    fun Δ ρ a b t u => RB Δ ρ b a u t.

  Lemma isLRFun_sym {Γ A B} (ΠA : ParamRedTy Prod Γ A B) RA RB f :
    isLRFunProp ΠA RA RB f ->
    isLRFunProp (ParamRedTy_sym ΠA) (DomRel_sym RA) (CodRel_sym RB) f.
  Proof.
    intros [A' t hA' hc hbody|f' hf].
    - constructor; [exact hA'| |].
      + cbn; etransitivity; [symmetry; apply eqdom|exact hc].
      + intros Δ a b ρ hΔ hab; exact (hbody Δ b a ρ hΔ hab).
    - constructor; eapply convneu_conv; [exact hf|apply eq].
  Qed.

  Lemma PiRedTmEq_sym {Γ A B} (ΠA : ParamRedTy Prod Γ A B) RA RB t u :
    PiRedTmEq ΠA RA RB u t ->
    PiRedTmEq (ParamRedTy_sym ΠA) (DomRel_sym RA) (CodRel_sym RB) t u.
  Proof.
    intros [nfL nfR redu redt funu funt htu happ].
    apply Build_PiRedTmEq with (nfL := nfR) (nfR := nfL).
    1,2: eapply redtmwf_conv; [eassumption|apply eq].
    1,2: apply isLRFun_sym; assumption.
    - eapply convtm_conv; [symmetry; exact htu|apply eq].
    - intros Δ a b ρ hΔ hab; exact (happ Δ b a ρ hΔ hab).
  Qed.

  (** A pair's codomain on the right needs the conversion of the two
      codomains at its first component, which the relation's escape
      gives; it is a hypothesis here. *)
  Lemma isLRPair_sym {Γ A B} (ΣA : ParamRedTy Sig Γ A B) RA RB p :
    (forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]])) ->
    isLRPairProp ΣA RA RB p ->
    isLRPairProp (ParamRedTy_sym ΣA) (DomRel_sym RA) (CodRel_sym RB) p.
  Proof.
    intros hcod [A' B' a b hA' hc hB' hcc ha hb|p' hp].
    - destruct (hcod a ha) as [hab].
      constructor; [exact hA'| |exact hB'| |exact ha|exact hb]; cbn.
      + etransitivity; [symmetry; apply eqdom|exact hc].
      + etransitivity; [symmetry; exact hab|exact hcc].
    - constructor; eapply convneu_conv; [exact hp|apply eq].
  Qed.

  Lemma SigRedTmEq_sym {Γ A B} (ΣA : ParamRedTy Sig Γ A B) RA RB t u :
    (forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]])) ->
    SigRedTmEq ΣA RA RB u t ->
    SigRedTmEq (ParamRedTy_sym ΣA) (DomRel_sym RA) (CodRel_sym RB) t u.
  Proof.
    intros hcod [nfL nfR redu redt pairu pairt htu hfst hsnd].
    apply Build_SigRedTmEq with (nfL := nfR) (nfR := nfL).
    1,2: eapply redtmwf_conv; [eassumption|apply eq].
    1,2: apply isLRPair_sym; assumption.
    - eapply convtm_conv; [symmetry; exact htu|apply eq].
    - intros Δ ρ hΔ; exact (hfst Δ ρ hΔ).
    - intros Δ ρ hΔ; exact (hsnd Δ ρ hΔ).
  Qed.

End SymmetryParam.
