(** The Π and Σ cases of D5's logical relation under a well-formed
    weakening: the reducibility data, weakened, with the relations of
    the domain and codomain composed with the weakening, the premises
    of the cases for any relation, and the term relations.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d: wkPoly,
    wkParamRedTy, wk_isLRFun, wkPiRedTerm, wkLRΠ, wk_isLRPair and
    wkLRΣ, here over term relations in place of reducibility packs.

    The file is D3's MLTTUniverses.LogicalRelation.WeakeningParam,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section WeakeningParam.
  Context `{GenericTypingProperties}.

  Variables (Γ Δ : context) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

  (** ** Dependent products and sums *)

  (** The domain is weakened by [ρ] and the codomain by [ρ] lifted. *)
  Definition ParamRedTy_wk {T A B}
    (hT : forall A' B', (T A' B')⟨ρ⟩ = T A'⟨ρ⟩ B'⟨wk_up A' ρ⟩)
    (P : ParamRedTy T Γ A B) : ParamRedTy T Δ A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    destruct P as [dL dR cL cR redL redR dtyL ctyL dtyR ctyR edom e].
    refine {| domL := dL⟨ρ⟩; domR := dR⟨ρ⟩;
      codL := cL⟨wk_up dL ρ⟩; codR := cR⟨wk_up dR ρ⟩ |}.
    - rewrite <- hT; exact (redtywf_wk ρ wfΔ redL).
    - rewrite <- hT; exact (redtywf_wk ρ wfΔ redR).
    - exact (wft_wk ρ wfΔ dtyL).
    - apply (wft_wk (wk_up dL ρ)); [|exact ctyL].
      apply wfc_cons; [exact wfΔ|exact (wft_wk ρ wfΔ dtyL)].
    - exact (wft_wk ρ wfΔ dtyR).
    - apply (wft_wk (wk_up dR ρ)); [|exact ctyR].
      apply wfc_cons; [exact wfΔ|exact (wft_wk ρ wfΔ dtyR)].
    - exact (convty_wk ρ wfΔ edom).
    - rewrite <- 2!hT; exact (convty_wk ρ wfΔ e).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma wk_prod' A' B' : (tProd A' B')⟨ρ⟩ = tProd A'⟨ρ⟩ B'⟨wk_up A' ρ⟩.
  Proof. symmetry; apply wk_prod. Qed.

  Lemma wk_sig' A' B' : (tSig A' B')⟨ρ⟩ = tSig A'⟨ρ⟩ B'⟨wk_up A' ρ⟩.
  Proof. symmetry; apply wk_sig. Qed.

  Definition PiRedTy_wk {A B} (ΠA : ParamRedTy tProd Γ A B) :
    ParamRedTy tProd Δ A⟨ρ⟩ B⟨ρ⟩ := ParamRedTy_wk wk_prod' ΠA.

  Definition SigRedTy_wk {A B} (ΣA : ParamRedTy tSig Γ A B) :
    ParamRedTy tSig Δ A⟨ρ⟩ B⟨ρ⟩ := ParamRedTy_wk wk_sig' ΣA.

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
    (P : RedRel) :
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
    (RB : CodRel Γ) (P : RedRel) :
    (forall Ξ a b (ρ' : Ξ ≤ Γ), [|- Ξ] -> RA Ξ ρ' a b ->
      P Ξ (codL Q)[a .: (ρ' >> tRel)] (codR Q)[b .: (ρ' >> tRel)]
        (RB Ξ ρ' a b)) ->
    forall Ξ a b (ρ' : Ξ ≤ Δ), [|- Ξ] -> DomRel_wk RA Ξ ρ' a b ->
      P Ξ (codL (ParamRedTy_wk hT Q))[a .: (ρ' >> tRel)]
        (codR (ParamRedTy_wk hT Q))[b .: (ρ' >> tRel)]
        (CodRel_wk RB Ξ ρ' a b).
  Proof.
    intros h Ξ a b ρ' hΞ hab; rewrite codL_wk, codR_wk.
    rewrite <- 2!wk_up_ren_subst.
    exact (h Ξ a b (ρ' ∘w ρ) hΞ hab).
  Qed.

  Lemma isLRFun_wk {A B} (ΠA : ParamRedTy tProd Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) f :
    isLRFun ΠA RA RB f ->
    isLRFun (PiRedTy_wk ΠA) (DomRel_wk RA) (CodRel_wk RB) f⟨ρ⟩.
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

  Lemma PiRedTmEq_wk {A B} (ΠA : ParamRedTy tProd Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) t u :
    PiRedTmEq ΠA RA RB t u ->
    PiRedTmEq (PiRedTy_wk ΠA) (DomRel_wk RA) (CodRel_wk RB) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR funL funR eq eqApp].
    apply (Build_PiRedTmEq _ _ _ _ _ _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩).
    all: try (unfold PiRedTy_wk; rewrite outTy_wk).
    all: try first [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (convtm_wk ρ wfΔ eq)|exact (isLRFun_wk ΠA RA RB nfL funL)
      |exact (isLRFun_wk ΠA RA RB nfR funR)].
    intros Ξ a b ρ' hΞ hab; unfold CodRel_wk; rewrite 2!wk_comp_ren_on.
      exact (eqApp Ξ a b (ρ' ∘w ρ) hΞ hab).
  Qed.

  Lemma wk_up_subst1 (A' P a : term) :
    P⟨wk_up A' ρ⟩[a⟨ρ⟩..] = P[a..]⟨ρ⟩.
  Proof. now bsimpl. Qed.

  Lemma isLRPair_wk {A B} (ΣA : ParamRedTy tSig Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) p :
    isLRPair ΣA RA RB p ->
    isLRPair (SigRedTy_wk ΣA) (DomRel_wk RA) (CodRel_wk RB) p⟨ρ⟩.
  Proof.
    intros [A' B' a b hA' hdom hB' hcod ha hb|q hq].
    - rewrite <- wk_pair; unfold SigRedTy_wk; constructor.
      + exact (wft_wk ρ wfΔ hA').
      + rewrite domL_wk; exact (convty_wk ρ wfΔ hdom).
      + rewrite wk_up_subst1; exact (wft_wk ρ wfΔ hB').
      + rewrite codL_wk, 2!wk_up_subst1; exact (convty_wk ρ wfΔ hcod).
      + intros Ξ ρ' hΞ; unfold DomRel_wk; rewrite wk_comp_ren_on.
        exact (ha Ξ (ρ' ∘w ρ) hΞ).
      + intros Ξ ρ' hΞ; unfold CodRel_wk; rewrite 2!wk_comp_ren_on.
        exact (hb Ξ (ρ' ∘w ρ) hΞ).
    - constructor; unfold SigRedTy_wk; rewrite outTy_wk.
      exact (convneu_wk ρ wfΔ hq).
  Qed.

  Lemma SigRedTmEq_wk {A B} (ΣA : ParamRedTy tSig Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) t u :
    SigRedTmEq ΣA RA RB t u ->
    SigRedTmEq (SigRedTy_wk ΣA) (DomRel_wk RA) (CodRel_wk RB) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR pairL pairR eq eqFst eqSnd].
    apply (Build_SigRedTmEq _ _ _ _ _ _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩).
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
