(** Symmetry of D5's logical relation: a derivation relating [A] to [B]
    with a term relation gives one relating [B] to [A] with the flipped
    term relation. With irrelevance, the term relation of a type related
    to itself is symmetric, and irrelevance holds on the right too.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, its symLR,
    whose symmetric derivation's term relation is the flipped one; and
    McTT (Jang, Gaulin, Hu and Pientka, McTT: A Verified Kernel for a
    Proof Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3, its
    per_univ_elem_sym, per_elem_sym and per_univ_elem_left_irrel, with
    the lower levels by well-founded induction on the level.
    The proof is D3's MLTTUniverses.LogicalRelation.Symmetry, with the
    cases of unit, booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Irrelevance,
    MLTTTarget.LogicalRelation.SymmetryCases,
    MLTTTarget.LogicalRelation.SymmetryCasesUnitBoolSum, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses Arith.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  SymmetryCases SymmetryCasesUnitBoolSum.

Section Symmetry.
  Context `{GenericTypingProperties}.

  (** The codomains of a reducible Σ type are convertible at a reducible
      first component. *)
  Lemma cod_conv {l rec Γ A B} (ΣA : ParamRedTy tSig Γ A B)
    (RA : DomRel Γ) (RB : CodRel Γ) :
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LR l rec Δ (codL ΣA)[a .: (ρ >> tRel)] (codR ΣA)[b .: (ρ >> tRel)]
        (RB Δ ρ a b)) ->
    forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]]).
  Proof.
    intros hcod a ha.
    pose proof (wfc_wft (domTyL _ _ _ _ ΣA)) as hΓ.
    destruct (escape (hcod Γ _ _ wk_id hΓ (ha Γ wk_id hΓ))) as [[_ _ hc]].
    constructor; rewrite 2!(eq_subst_scons (Γ := Γ) a); exact hc.
  Qed.

  (** ** Symmetry at one level *)

  Lemma LR_sym {l rec} :
    (forall j Γ A B R, j < l -> rec j Γ A B R -> exists R', rec j Γ B A R') ->
    forall Γ A B R, LR l rec Γ A B R -> LR l rec Γ B A (fun t u => R u t).
  Proof.
    intros hrec Γ A B R h.
    induction h as [Γ A B R h hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R ΣA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R NA hE|Γ A B R NA hE
      |Γ A B R IA RT hT ihT hPER hlhs hrhs hE
      |Γ A B R UA hE|Γ A B R BA hE
      |Γ A B R SA RL RR hL ihL hR ihR hE].
    - apply (LRU (URedTy_sym h)); cbn; intros t u; split; intros htu.
      + eapply URedTmEq_sym; [|apply hE; exact htu].
        intros ????; apply hrec, URedTy_lt.
      + apply hE; eapply URedTmEq_sym; [|exact htu].
        intros ????; apply hrec, URedTy_lt.
    - apply (LRne _ _ (neRedTy_sym neA)); intros t u; split; intros htu.
      + eapply neRedTmEq_sym; [apply neRedTy_eq|apply hE; exact htu].
      + apply hE; eapply neRedTmEq_sym; [symmetry; apply neRedTy_eq|exact htu].
    - apply (LRPi _ _ (ParamRedTy_sym ΠA) (DomRel_sym RA) (CodRel_sym RB)).
      + intros Δ ρ hΔ; exact (ihdom Δ ρ hΔ).
      + intros Δ a b ρ hΔ hab; exact (ihcod Δ b a ρ hΔ hab).
      + intros t u; split; intros htu.
        * apply PiRedTmEq_sym, hE; exact htu.
        * apply hE; eapply (PiRedTmEq_irrel_impl
            (ParamRedTy_sym (ParamRedTy_sym ΠA)) ΠA
            (DomRel_sym (DomRel_sym RA)) RA (CodRel_sym (CodRel_sym RB)) RB);
            [reflexivity|reflexivity|intros; apply RelEquiv_refl
            |intros; apply RelEquiv_refl|].
          apply PiRedTmEq_sym in htu; exact htu.
    - pose proof (cod_conv ΣA RA RB hcod) as hc.
      apply (LRSig _ _ (ParamRedTy_sym ΣA) (DomRel_sym RA) (CodRel_sym RB)).
      + intros Δ ρ hΔ; exact (ihdom Δ ρ hΔ).
      + intros Δ a b ρ hΔ hab; exact (ihcod Δ b a ρ hΔ hab).
      + intros t u; split; intros htu.
        * apply SigRedTmEq_sym; [exact hc|apply hE; exact htu].
        * apply hE; eapply (SigRedTmEq_irrel_impl
            (ParamRedTy_sym (ParamRedTy_sym ΣA)) ΣA
            (DomRel_sym (DomRel_sym RA)) RA (CodRel_sym (CodRel_sym RB)) RB);
            [reflexivity|reflexivity|intros; apply RelEquiv_refl
            |intros; apply RelEquiv_refl|].
          apply SigRedTmEq_sym in htu; [exact htu|].
          intros a ha; destruct (hc a ha) as [hca]; constructor; symmetry; exact hca.
    - apply (LRNat _ _ (NatRedTy_sym NA)); intros t u; split; intros htu.
      + apply NatRedTmEq_sym, hE; exact htu.
      + apply hE, NatRedTmEq_sym; exact htu.
    - apply (LREmpty _ _ (EmptyRedTy_sym NA)); intros t u; split; intros htu.
      + apply EmptyRedTmEq_sym, hE; exact htu.
      + apply hE, EmptyRedTmEq_sym; exact htu.
    - destruct (escape hT) as [[_ _ hty]].
      apply (LRId _ _ (IdRedTy_sym IA) (fun a b => RT b a) ihT (PER_flip RT hPER)
        hlhs hrhs).
      intros t u; split; intros htu.
      + apply IdRedTmEq_sym; [exact hPER|exact hlhs|exact hrhs|exact hty|].
        apply hE; exact htu.
      + apply hE; eapply (IdRedTmEq_irrel_impl (IdRedTy_sym (IdRedTy_sym IA)) IA
          _ RT);
          [reflexivity|reflexivity|reflexivity|apply RelEquiv_refl|].
        apply IdRedTmEq_sym in htu;
          [exact htu|apply PER_flip; exact hPER|exact hlhs|exact hrhs|].
        cbn; symmetry; exact hty.
    - apply (LRUnit _ _ (UnitRedTy_sym UA)); intros t u; split; intros htu.
      + apply UnitRedTmEq_sym, hE; exact htu.
      + apply hE, UnitRedTmEq_sym; exact htu.
    - apply (LRBool _ _ (BoolRedTy_sym BA)); intros t u; split; intros htu.
      + apply BoolRedTmEq_sym, hE; exact htu.
      + apply hE, BoolRedTmEq_sym; exact htu.
    - destruct (escape hL) as [[_ _ hl]]; destruct (escape hR) as [[_ _ hr]].
      apply (LRSum _ _ (SumRedTy_sym SA) (fun a b => RL b a)
        (fun a b => RR b a) ihL ihR).
      intros t u; split; intros htu.
      + apply SumRedTmEq_sym; [exact hl|exact hr|]; apply hE; exact htu.
      + apply hE; eapply (SumRedTmEq_irrel_impl
          (SumRedTy_sym (SumRedTy_sym SA)) SA _ RL _ RR);
          [reflexivity|reflexivity|apply RelEquiv_refl|apply RelEquiv_refl|].
        apply SumRedTmEq_sym in htu; [exact htu|cbn; symmetry; exact hl
          |cbn; symmetry; exact hr].
  Qed.

  (** ** Symmetry *)

  Theorem LogRel_sym {l Γ A B R} :
    LogRel l Γ A B R -> LogRel l Γ B A (fun t u => R u t).
  Proof.
    revert Γ A B R; induction l as [l ih] using lt_wf_ind.
    intros Γ A B R h; unfold LogRel; apply LR_sym; [|exact h].
    intros j Γ' A' B' R' hj hr; rewrite LogRelBelow_lt in * by exact hj.
    eexists; exact (ih j hj _ _ _ _ hr).
  Qed.

  Lemma RedTyEq_sym {l Γ A B} : [Γ ||-<l> A ≅ B] -> [Γ ||-<l> B ≅ A].
  Proof. intros [R h]; eexists; exact (LogRel_sym h). Qed.

  (** The term relation of a type related to itself is symmetric. *)
  Lemma LogRel_tm_sym {l Γ A R t u} :
    LogRel l Γ A A R -> R t u -> R u t.
  Proof. intros h; apply (LogRel_irrel h (LogRel_sym h)). Qed.

  Lemma RedTmEq_sym {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> [Γ ||-<l> u ≅ t : A].
  Proof.
    intros [R [h hR]]; exists R; split; [exact h|exact (LogRel_tm_sym h hR)].
  Qed.

  (** Two derivations with the same right type have equivalent term
      relations. *)
  Lemma LogRel_irrel_right {l l' Γ A A' B R R'} :
    LogRel l Γ A B R -> LogRel l' Γ A' B R' -> RelEquiv R R'.
  Proof.
    intros h h' t u.
    exact (LogRel_irrel (LogRel_sym h) (LogRel_sym h') u t).
  Qed.

End Symmetry.
