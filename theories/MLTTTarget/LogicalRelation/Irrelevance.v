(** Irrelevance of D5's logical relation: two derivations that relate
    the same type on the left, at any levels and with any types on the
    right, have equivalent term relations, since each case defines its
    term relation from the weak-head normal form of the left type.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, whose
    irrelevance compares two reducibility proofs of the same type; and
    McTT (Jang, Gaulin, Hu and Pientka, McTT: A Verified Kernel for a
    Proof Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3, its
    per_univ_elem_right_irrel, by induction on one derivation and
    inversion of the other.
    The proof is D3's MLTTUniverses.LogicalRelation.Irrelevance, with
    the cases of unit, booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section Irrelevance.
  Context `{GenericTypingProperties}.

  (** ** The term relations of each case *)

  (** Functions and pairs: equal weak-head normal forms of the left
      types, and equivalent relations of the domain and of the codomain
      at related terms, give equivalent term relations. One direction
      is proved, the hypotheses being symmetric. *)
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

  Lemma PiRedTmEq_irrel_impl {Γ A C B B'}
    (ΠA : ParamRedTy tProd Γ A B) (ΠA' : ParamRedTy tProd Γ C B')
    (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    domL ΠA = domL ΠA' -> codL ΠA = codL ΠA' ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    forall t u, PiRedTmEq ΠA RA RB t u -> PiRedTmEq ΠA' RA' RB' t u.
  Proof.
    intros eD eC hA hB t u [nfL nfR redt redu funL funR htu happ].
    pose proof (outTy_eq ΠA ΠA' eD eC) as eT.
    assert (hfun : forall f, isLRFun ΠA RA RB f -> isLRFun ΠA' RA' RB' f).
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

  Lemma SigRedTmEq_irrel_impl {Γ A C B B'}
    (ΣA : ParamRedTy tSig Γ A B) (ΣA' : ParamRedTy tSig Γ C B')
    (RA RA' : DomRel Γ) (RB RB' : CodRel Γ) :
    domL ΣA = domL ΣA' -> codL ΣA = codL ΣA' ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b)) ->
    forall t u, SigRedTmEq ΣA RA RB t u -> SigRedTmEq ΣA' RA' RB' t u.
  Proof.
    intros eD eC hA hB t u [nfL nfR redt redu pairL pairR htu hfst hsnd].
    pose proof (outTy_eq ΣA ΣA' eD eC) as eT.
    assert (hpair : forall p, isLRPair ΣA RA RB p -> isLRPair ΣA' RA' RB' p).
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

  Lemma SumRedTmEq_irrel_impl {Γ A C B B'}
    (SA : SumRedTy Γ A B) (SA' : SumRedTy Γ C B')
    (RL RL' RR RR' : term -> term -> Prop) :
    SumRedTy_lhsL SA = SumRedTy_lhsL SA' ->
    SumRedTy_rhsL SA = SumRedTy_rhsL SA' ->
    RelEquiv RL RL' -> RelEquiv RR RR' ->
    forall t u, SumRedTmEq SA RL RR t u -> SumRedTmEq SA' RL' RR' t u.
  Proof.
    intros eL eR hL hR t u [nfL nfR redt redu htu hprop].
    assert (eO : SumRedTy_outTy SA = SumRedTy_outTy SA')
      by (unfold SumRedTy_outTy; now rewrite eL, eR).
    econstructor; [rewrite <- eO; eassumption|rewrite <- eO; eassumption
      |rewrite <- eO; eassumption|].
    destruct hprop as [?????????????? hab|?????????????? hab|n n' ???].
    - constructor; rewrite <- ?eL, <- ?eR; try assumption; apply hL; exact hab.
    - constructor; rewrite <- ?eL, <- ?eR; try assumption; apply hR; exact hab.
    - constructor; rewrite <- eO; assumption.
  Qed.

  (** ** Irrelevance *)

  (** The left type determines the shape of the derivation. *)
  Lemma ne_whnf {Γ A B} (neA : neRedTy Γ A B) :
    whnf (tEl (neRedTy_tyL Γ A B neA)).
  Proof.
    constructor; constructor;
      [eapply convneu_whne, neRedTy_neL|apply neRedTy_liftL].
  Qed.

  (** The reduction of the left type that a derivation's case gives. *)
  Ltac pose_left_red H r :=
    lazymatch type of H with
    | neRedTy _ _ _ => pose proof (neRedTy_redL _ _ _ H) as r
    | ParamRedTy _ _ _ _ => pose proof (redL _ _ _ _ H) as r
    | IdRedTy _ _ _ => pose proof (IdRedTy_redL _ _ _ H) as r
    | SumRedTy _ _ _ => pose proof (SumRedTy_redL _ _ _ H) as r
    end.

  (** Two reductions of one type to distinct weak-head normal forms. *)
  Ltac left_clash :=
    match goal with
    | r : [?Γ |- ?A :⤳*: ?X], r' : [?Γ |- ?A :⤳*: ?Y] |- _ =>
      let e := fresh "e" in
      assert (e : X = Y)
        by (eapply redtywf_det; [solve [constructor|apply ne_whnf]
          |solve [constructor|apply ne_whnf]|exact r|exact r']);
      discriminate e
    end.

  (** Two reductions of one type to weak-head normal forms agree. *)
  Ltac left_eq r r' e :=
    lazymatch type of r with [_ |- _ :⤳*: ?X] =>
    lazymatch type of r' with [_ |- _ :⤳*: ?Y] =>
      assert (e : X = Y) by (eapply redtywf_det;
        [solve [constructor|apply ne_whnf]|solve [constructor|apply ne_whnf]
        |exact r|exact r'])
    end end.

  Lemma LogRel_irrel {l l' Γ A B B' R R'} :
    LogRel l Γ A B R -> LogRel l' Γ A B' R' -> RelEquiv R R'.
  Proof.
    unfold LogRel; intros h; revert l' B' R'.
    induction h as [Γ A B R [j hj redA redB] hE
      |Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R ΣA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R IA RT hT ihT ??? hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R SA RL RR hL ihL hR ihR hE];
      intros l' B' R' h';
      try pose_left_red neA rL; try pose_left_red ΠA rL;
      try pose_left_red ΣA rL; try pose_left_red IA rL;
      try pose_left_red SA rL;
      destruct h' as [???? [j' hj' redA' redB'] hE'
      |???? neA' hE'
      |???? ΠA' RA' RB' hdom' hcod' hE'
      |???? ΣA' RA' RB' hdom' hcod' hE'
      |???? [redA' redB'] hE'|???? [redA' redB'] hE'
      |???? IA' RT' hT' ??? hE'
      |???? [redA' redB'] hE'|???? [redA' redB'] hE'
      |???? SA' RL' RR' hL' hR' hE'];
      try pose_left_red neA' rL'; try pose_left_red ΠA' rL';
      try pose_left_red ΣA' rL'; try pose_left_red IA' rL';
      try pose_left_red SA' rL'.
    all: eapply RelEquiv_trans; [exact hE|]; eapply RelEquiv_trans;
      [|apply RelEquiv_sym; exact hE'].
    (* Mismatched shapes: the left type reduces to two distinct weak-head
       normal forms. *)
    all: try solve [exfalso; left_clash].
    (* Matching shapes: the normal forms agree, and so do the relations
       of the parts, by induction. Π and Σ first. *)
    3,4: left_eq rL rL' e; injection e as eD eC;
      assert (hA : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ))
        by (intros Δ ρ hΔ; eapply ihdom; [exact hΔ|];
          rewrite eD; apply hdom'; exact hΔ);
      assert (hB : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        RelEquiv (RB Δ ρ a b) (RB' Δ ρ a b))
        by (intros Δ a b ρ hΔ hab; eapply ihcod; [exact hΔ|exact hab|];
          rewrite eC; apply hcod'; [exact hΔ|]; apply hA; assumption);
      destruct (DomCod_equiv_sym RA RA' RB RB' hA hB) as [hA' hB'];
      intros t u; split.
    3,4: apply PiRedTmEq_irrel_impl; auto.
    3,4: apply SigRedTmEq_irrel_impl; auto.
    - cbn in *; left_eq redA redA' e; injection e as <-.
      rewrite (LogRelBelow_lt l j hj), (LogRelBelow_lt l' j hj').
      apply RelEquiv_refl.
    - left_eq rL rL' e; unfold neRedTy_ty; rewrite e; apply RelEquiv_refl.
    - apply RelEquiv_refl.
    - apply RelEquiv_refl.
    - left_eq rL rL' e; injection e as eT ex ey.
      assert (hRT : RelEquiv RT RT') by (eapply ihT; rewrite eT; exact hT').
      intros t u; split; apply IdRedTmEq_irrel_impl; auto using RelEquiv_sym.
    - apply RelEquiv_refl.
    - apply RelEquiv_refl.
    - left_eq rL rL' e; injection e as eL eR.
      assert (hRL : RelEquiv RL RL') by (eapply ihL; rewrite eL; exact hL').
      assert (hRR : RelEquiv RR RR') by (eapply ihR; rewrite eR; exact hR').
      intros t u; split; apply SumRedTmEq_irrel_impl; auto using RelEquiv_sym.
  Qed.

  (** Reducibly equal terms are related by the term relation of every
      derivation of their type, at any level. *)
  Lemma LogRel_irrel_tm {l l' Γ t u A B R} :
    [Γ ||-<l> t ≅ u : A] -> LogRel l' Γ A B R -> R t u.
  Proof.
    intros [R0 [h hR]] h'; apply (LogRel_irrel h h'); exact hR.
  Qed.

  (** So reducible equality of terms holds at every level at which their
      type is reducible. *)
  Lemma RedTmEq_level {l l' Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> [Γ ||-<l'> A] -> [Γ ||-<l'> t ≅ u : A].
  Proof.
    intros htu [R h]; exists R; split; [exact h|].
    exact (LogRel_irrel_tm htu h).
  Qed.

End Irrelevance.
