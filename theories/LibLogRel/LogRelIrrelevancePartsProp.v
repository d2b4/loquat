(** The parts of the irrelevance of the Prop-valued logical relations of
    D3 and D5 that do not look at a system's relation, generic over the
    terms: the term relations of Π, Σ and identity types carried from
    one derivation's data to another's with the same left type, along
    equivalent relations of the parts. The systems keep their induction
    on the relation, which compares two derivations by the weak-head
    normal forms of their left types.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, whose
    irrelevance compares two reducibility proofs of the same type, with
    the relations of the parts in place of their reducibility proofs.
    Moved here from D3's LogicalRelation/Irrelevance.v and its copy in
    MLTTTarget, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations LogRelPreludeProp LogRelPiProp
  LogRelSigProp LogRelIdProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

Section IrrelevanceParts.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** ** The data of Π and Σ types *)

  (** Equal parts give equal left types. *)
  Lemma outTy_eq {T Γ A C B B'} (P : ParamRedTy T Γ A B)
    (P' : ParamRedTy T Γ C B') :
    domL P = domL P' -> codL P = codL P' -> outTy P = outTy P'.
  Proof. intros eD eC; unfold outTy; now rewrite eD, eC. Qed.

  (** The codomains' relations agree at terms related on either side. *)
  Lemma CodRel_equiv' {Γ} (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA' Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b).
  Proof. intros hA hB Δ a b ρ hΔ hab; apply hB; [exact hΔ|]; apply hA; assumption. Qed.

  (** The symmetric hypotheses, for the other direction. *)
  Lemma DomCod_equiv_sym {Γ} (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA' Δ ρ) (RA Δ ρ)) *
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA' Δ ρ a b ->
      RelEquiv (RB' Δ ρ a b) (RB Δ ρ a b)).
  Proof.
    intros hA hB; split.
    - intros Δ ρ hΔ; apply RelEquiv_sym, hA; exact hΔ.
    - intros Δ a b ρ hΔ hab; apply RelEquiv_sym, hB; [exact hΔ|].
      apply hA; assumption.
  Qed.

End IrrelevanceParts.

Section IrrelevancePi.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Prod Lam App : term -> term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation isLRFunProp := (isLRFunProp (Lam := Lam)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).

  (** ** Functions and pairs *)

  (** Equal weak-head normal forms of the left types, and equivalent
      relations of the domain and of the codomain at related terms, give
      equivalent term relations. One direction is proved, the hypotheses
      being symmetric. *)
  Lemma PiRedTmEq_irrel_impl {Γ A C B B'}
    (ΠA : ParamRedTy Prod Γ A B) (ΠA' : ParamRedTy Prod Γ C B')
    (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    domL ΠA = domL ΠA' -> codL ΠA = codL ΠA' ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    forall t u, PiRedTmEq ΠA RA RB t u -> PiRedTmEq ΠA' RA' RB' t u.
  Proof.
    intros eD eC hA hB t u [nfL nfR redt redu funL funR htu happ].
    pose proof (outTy_eq ΠA ΠA' eD eC) as eT.
    assert (hfun : forall f, isLRFunProp ΠA RA RB f -> isLRFunProp ΠA' RA' RB' f).
    { intros ? [A' f' hA' hdA hf|g hf].
      - constructor; [exact hA'|rewrite <- eD; exact hdA|].
        intros Δ a b ρ hΔ hab; apply (CodRel_equiv' RA RA' RB RB' hA hB);
          [exact hΔ|exact hab|]; apply hf; [exact hΔ|]; apply hA; assumption.
      - constructor; rewrite <- eT; exact hf. }
    econstructor; [rewrite <- eT; eassumption|rewrite <- eT; eassumption
      |apply hfun; eassumption|apply hfun; eassumption
      |rewrite <- eT; eassumption|].
    intros Δ a b ρ hΔ hab; apply (CodRel_equiv' RA RA' RB RB' hA hB);
      [exact hΔ|exact hab|]; apply happ; [exact hΔ|]; apply hA; assumption.
  Qed.

End IrrelevancePi.

Section IrrelevanceSig.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation isLRPairProp := (isLRPairProp (Pair := Pair)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  Lemma SigRedTmEq_irrel_impl {Γ A C B B'}
    (ΣA : ParamRedTy Sig Γ A B) (ΣA' : ParamRedTy Sig Γ C B')
    (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    domL ΣA = domL ΣA' -> codL ΣA = codL ΣA' ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    forall t u, SigRedTmEq ΣA RA RB t u -> SigRedTmEq ΣA' RA' RB' t u.
  Proof.
    intros eD eC hA hB t u [nfL nfR redt redu pairL pairR htu hfst hsnd].
    pose proof (outTy_eq ΣA ΣA' eD eC) as eT.
    assert (hpair : forall p, isLRPairProp ΣA RA RB p -> isLRPairProp ΣA' RA' RB' p).
    { intros ? [A2 B2 a b hA' hdA hB0 hcB ha hb|p hp].
      - constructor; [exact hA'|rewrite <- eD; exact hdA|exact hB0
          |rewrite <- eC; exact hcB| |].
        + intros Δ ρ hΔ; apply hA; [exact hΔ|]; apply ha; exact hΔ.
        + intros Δ ρ hΔ; apply hB; [exact hΔ|apply ha; exact hΔ|].
          apply hb; exact hΔ.
      - constructor; rewrite <- eT; exact hp. }
    econstructor; [rewrite <- eT; eassumption|rewrite <- eT; eassumption
      |apply hpair; eassumption|apply hpair; eassumption
      |rewrite <- eT; eassumption| |].
    - intros Δ ρ hΔ; apply hA; [exact hΔ|]; apply hfst; exact hΔ.
    - intros Δ ρ hΔ; apply hB; [exact hΔ|apply hfst; exact hΔ|].
      apply hsnd; exact hΔ.
  Qed.

End IrrelevanceSig.

Section IrrelevanceId.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Id : term -> term -> term -> term} {Refl : term -> term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation IdRedTy := (IdRedTy (term := term) (Id := Id)).
  Local Notation IdRedTmEq := (IdRedTmEq (term := term) (Id := Id) (Refl := Refl)).

  (** ** Identity types *)

  Lemma IdRedTmEq_irrel_impl {Γ A C B B'}
    (IA : IdRedTy Γ A B) (IA' : IdRedTy Γ C B') (RT RT' : term -> term -> Prop) :
    IdRedTy_tyL IA = IdRedTy_tyL IA' ->
    IdRedTy_lhsL IA = IdRedTy_lhsL IA' ->
    IdRedTy_rhsL IA = IdRedTy_rhsL IA' ->
    RelEquiv RT RT' ->
    forall t u, IdRedTmEq IA RT t u -> IdRedTmEq IA' RT' t u.
  Proof.
    intros eT ex ey hT t u [nfL nfR redt redu htu hprop].
    assert (eO : IdRedTy_outTy IA = IdRedTy_outTy IA')
      by (unfold IdRedTy_outTy; now rewrite eT, ex, ey).
    econstructor; [rewrite <- eO; eassumption|rewrite <- eO; eassumption
      |rewrite <- eO; eassumption|].
    destruct hprop as [A' A'' x x' ?????? hl hl' hr hr'|n n' ???].
    - constructor; try assumption; rewrite <- ?eT, <- ?ex, <- ?ey;
        try assumption; apply hT; assumption.
    - constructor; rewrite <- eO; assumption.
  Qed.

End IrrelevanceId.
