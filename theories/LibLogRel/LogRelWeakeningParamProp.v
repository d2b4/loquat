(** The Π and Σ cases of the Prop-valued logical relations of D3 and D5
    under a well-formed weakening, generic over the terms: the
    reducibility data, weakened, with the relations of the domain and
    codomain composed with the weakening, the premises of the cases for
    any relation, and the term relations. The formers' renaming laws
    are LibLogRel.Syntax.PiLaws's and SigIdLaws's.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d: wkPoly,
    wkParamRedTy, wk_isLRFun, wkPiRedTerm, wkLRΠ, wk_isLRPair and
    wkLRΣ, here over term relations in place of reducibility packs.
    Moved here from the copies of D3's LogicalRelation/WeakeningParam.v
    in MLTTUniverses and MLTTTarget, with the terms made a parameter and
    the renaming of the formers taken from their law classes.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties LogRelPreludeProp
  LogRelPiProp LogRelSigProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening WellWeakening
  WellWeakeningLemmas WeakeningSubstLemmas PiLaws SigIdLaws.
Import UnscopedNotations.

Section WeakeningParam.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    {whne : term -> Type} {red : term -> term -> Set}
    {Rel : HasRel term} {Prod : HasProd term} {Lam : HasLam term} {App : HasApp term}
    {Sig : HasSig term} {Pair : HasPair term} {Fst : HasFst term} {Snd : HasSnd term}
    {Id : HasId term} {Refl : HasRefl term} {IdElim : HasIdElim term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Variables (Γ Δ : list term) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

  Local Notation isLRFunProp := (isLRFunProp (Lam := Lam)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation isLRPairProp := (isLRPairProp (Pair := Pair)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  (** The weakening of a well-typed reduction of types. *)
  Lemma redtywf_param_wk {A B} : [Γ |- A :⤳*: B] -> [Δ |- A⟨ρ⟩ :⤳*: B⟨ρ⟩].
  Proof. intros []; constructor; [now eapply wft_wk|now eapply redty_wk]. Qed.

  (** ** Dependent products and sums *)

  (** The domain is weakened by [ρ] and the codomain by [ρ] lifted. *)
  Definition ParamRedTy_wk {T A B}
    (hT : forall A' B', (T A' B')⟨ρ⟩ = T A'⟨ρ⟩ B'⟨wk_up A' ρ⟩)
    (P : ParamRedTy T Γ A B) : ParamRedTy T Δ A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    destruct P as [dL dR cL cR redL redR dtyL ctyL dtyR ctyR edom e].
    refine {| domL := dL⟨ρ⟩; domR := dR⟨ρ⟩;
      codL := cL⟨wk_up dL ρ⟩; codR := cR⟨wk_up dR ρ⟩ |}.
    - rewrite <- hT; exact (redtywf_param_wk redL).
    - rewrite <- hT; exact (redtywf_param_wk redR).
    - exact (wft_wk ρ wfΔ dtyL).
    - apply (wft_wk (wk_up dL ρ)); [|exact ctyL].
      apply wfc_cons; [exact wfΔ|exact (wft_wk ρ wfΔ dtyL)].
    - exact (wft_wk ρ wfΔ dtyR).
    - apply (wft_wk (wk_up dR ρ)); [|exact ctyR].
      apply wfc_cons; [exact wfΔ|exact (wft_wk ρ wfΔ dtyR)].
    - exact (convty_wk ρ wfΔ edom).
    - rewrite <- 2!hT; exact (convty_wk ρ wfΔ e).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma wk_prod' A' B' : (Prod A' B')⟨ρ⟩ = Prod A'⟨ρ⟩ B'⟨wk_up A' ρ⟩.
  Proof. symmetry; apply wk_prod. Qed.

  Lemma wk_sig' A' B' : (Sig A' B')⟨ρ⟩ = Sig A'⟨ρ⟩ B'⟨wk_up A' ρ⟩.
  Proof. symmetry; apply wk_sig. Qed.

  Definition PiRedTy_wk {A B} (ΠA : ParamRedTy Prod Γ A B) :
    ParamRedTy Prod Δ A⟨ρ⟩ B⟨ρ⟩ := ParamRedTy_wk wk_prod' ΠA.

  Definition SigRedTy_wk {A B} (ΣA : ParamRedTy Sig Γ A B) :
    ParamRedTy Sig Δ A⟨ρ⟩ B⟨ρ⟩ := ParamRedTy_wk wk_sig' ΣA.

  Lemma domL_wk {T A B} hT (P : ParamRedTy T Γ A B) :
    domL (ParamRedTy_wk hT P) = (domL P)⟨ρ⟩.
  Proof. destruct P; reflexivity. Qed.

  Lemma domR_wk {T A B} hT (P : ParamRedTy T Γ A B) :
    domR (ParamRedTy_wk hT P) = (domR P)⟨ρ⟩.
  Proof. destruct P; reflexivity. Qed.

  Lemma codL_wk {T A B} hT (P : ParamRedTy T Γ A B) :
    codL (ParamRedTy_wk hT P) = (codL P)⟨wk_up (domL P) ρ⟩.
  Proof. destruct P; reflexivity. Qed.

  Lemma codR_wk {T A B} hT (P : ParamRedTy T Γ A B) :
    codR (ParamRedTy_wk hT P) = (codR P)⟨wk_up (domR P) ρ⟩.
  Proof. destruct P; reflexivity. Qed.

  Lemma outTy_wk {T A B} hT (P : ParamRedTy T Γ A B) :
    outTy (ParamRedTy_wk hT P) = (outTy P)⟨ρ⟩.
  Proof. destruct P; unfold outTy; cbn; symmetry; apply hT. Qed.

  (** The relations of the parts, composed with the weakening. *)
  Definition DomRel_wk (RA : DomRel Γ) : DomRel Δ :=
    fun Ξ ρ' => RA Ξ (ρ' ∘w ρ).

  Definition CodRel_wk (RB : CodRel Γ) : CodRel Δ :=
    fun Ξ ρ' => RB Ξ (ρ' ∘w ρ).

  (** The premises of the Π and Σ cases, for any relation [P]. *)
  Lemma dom_wk {T A B} hT (Q : ParamRedTy T Γ A B) (RA : DomRel Γ)
    (P : RedRel term) :
    (forall Ξ (ρ' : Ξ ≤ Γ), [|- Ξ] ->
      P Ξ (domL Q)⟨ρ'⟩ (domR Q)⟨ρ'⟩ (RA Ξ ρ')) ->
    forall Ξ (ρ' : Ξ ≤ Δ), [|- Ξ] ->
      P Ξ (domL (ParamRedTy_wk hT Q))⟨ρ'⟩ (domR (ParamRedTy_wk hT Q))⟨ρ'⟩
        (DomRel_wk RA Ξ ρ').
  Proof.
    intros h Ξ ρ' hΞ; rewrite domL_wk, domR_wk, 2!wk_comp_ren_on.
    exact (h Ξ (ρ' ∘w ρ) hΞ).
  Qed.

  Lemma cod_wk {T A B} hT (Q : ParamRedTy T Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) (P : RedRel term) :
    (forall Ξ a b (ρ' : Ξ ≤ Γ), [|- Ξ] -> RA Ξ ρ' a b ->
      P Ξ (codL Q)[a .: (ρ' >> ids)] (codR Q)[b .: (ρ' >> ids)]
        (RB Ξ ρ' a b)) ->
    forall Ξ a b (ρ' : Ξ ≤ Δ), [|- Ξ] -> DomRel_wk RA Ξ ρ' a b ->
      P Ξ (codL (ParamRedTy_wk hT Q))[a .: (ρ' >> ids)]
        (codR (ParamRedTy_wk hT Q))[b .: (ρ' >> ids)]
        (CodRel_wk RB Ξ ρ' a b).
  Proof.
    intros h Ξ a b ρ' hΞ hab; rewrite codL_wk, codR_wk.
    rewrite <- 2!wk_up_ren_subst.
    exact (h Ξ a b (ρ' ∘w ρ) hΞ hab).
  Qed.

  Lemma isLRFun_wk {A B} (ΠA : ParamRedTy Prod Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) f :
    isLRFunProp ΠA RA RB f ->
    isLRFunProp (PiRedTy_wk ΠA) (DomRel_wk RA) (CodRel_wk RB) f⟨ρ⟩.
  Proof.
    intros [A' g hA' hdom hg|g hg].
    - rewrite <- wk_lam; constructor.
      + exact (wft_wk ρ wfΔ hA').
      + unfold PiRedTy_wk; rewrite domL_wk; exact (convty_wk ρ wfΔ hdom).
      + intros Ξ a b ρ' hΞ hab; unfold CodRel_wk.
        rewrite <- 2!wk_up_ren_subst.
        exact (hg Ξ a b (ρ' ∘w ρ) hΞ hab).
    - constructor; unfold PiRedTy_wk; rewrite outTy_wk.
      exact (convneu_wk ρ wfΔ hg).
  Qed.

  Lemma PiRedTmEq_wk {A B} (ΠA : ParamRedTy Prod Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) t u :
    PiRedTmEq ΠA RA RB t u ->
    PiRedTmEq (PiRedTy_wk ΠA) (DomRel_wk RA) (CodRel_wk RB) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR funL funR eq eqApp].
    apply Build_PiRedTmEq with (nfL := nfL⟨ρ⟩) (nfR := nfR⟨ρ⟩).
    all: try (unfold PiRedTy_wk; rewrite outTy_wk).
    all: try first [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (convtm_wk ρ wfΔ eq)|exact (isLRFun_wk ΠA RA RB nfL funL)
      |exact (isLRFun_wk ΠA RA RB nfR funR)].
    intros Ξ a b ρ' hΞ hab; unfold CodRel_wk; rewrite 2!wk_comp_ren_on.
      exact (eqApp Ξ a b (ρ' ∘w ρ) hΞ hab).
  Qed.

  Lemma isLRPair_wk {A B} (ΣA : ParamRedTy Sig Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) p :
    isLRPairProp ΣA RA RB p ->
    isLRPairProp (SigRedTy_wk ΣA) (DomRel_wk RA) (CodRel_wk RB) p⟨ρ⟩.
  Proof.
    intros [A' B' a b hA' hdom hB' hcod ha hb|q hq].
    - rewrite <- wk_pair; unfold SigRedTy_wk; constructor.
      + exact (wft_wk ρ wfΔ hA').
      + rewrite domL_wk; exact (convty_wk ρ wfΔ hdom).
      + rewrite <-subst_ren_wk_up; exact (wft_wk ρ wfΔ hB').
      + rewrite codL_wk, <-2!subst_ren_wk_up; exact (convty_wk ρ wfΔ hcod).
      + intros Ξ ρ' hΞ; unfold DomRel_wk; rewrite wk_comp_ren_on.
        exact (ha Ξ (ρ' ∘w ρ) hΞ).
      + intros Ξ ρ' hΞ; unfold CodRel_wk; rewrite 2!wk_comp_ren_on.
        exact (hb Ξ (ρ' ∘w ρ) hΞ).
    - constructor; unfold SigRedTy_wk; rewrite outTy_wk.
      exact (convneu_wk ρ wfΔ hq).
  Qed.

  Lemma SigRedTmEq_wk {A B} (ΣA : ParamRedTy Sig Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) t u :
    SigRedTmEq ΣA RA RB t u ->
    SigRedTmEq (SigRedTy_wk ΣA) (DomRel_wk RA) (CodRel_wk RB) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR pairL pairR eq eqFst eqSnd].
    apply Build_SigRedTmEq with (nfL := nfL⟨ρ⟩) (nfR := nfR⟨ρ⟩).
    all: try (unfold SigRedTy_wk; rewrite outTy_wk).
    all: try first [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (convtm_wk ρ wfΔ eq)|exact (isLRPair_wk ΣA RA RB nfL pairL)
      |exact (isLRPair_wk ΣA RA RB nfR pairR)].
    - intros Ξ ρ' hΞ; unfold DomRel_wk; rewrite 2!wk_comp_ren_on.
      exact (eqFst Ξ (ρ' ∘w ρ) hΞ).
    - intros Ξ ρ' hΞ; unfold CodRel_wk; rewrite 2!wk_comp_ren_on.
      exact (eqSnd Ξ (ρ' ∘w ρ) hΞ).
  Qed.

End WeakeningParam.
