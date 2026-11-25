(** Transitivity of D5's logical relation: derivations relating [A] to
    [B] and [B] to [C], at any levels, give one relating [A] to [C] with
    the first term relation, and terms related by the two term relations
    in turn are related by the first. So the term relation of a type
    related to itself is a partial equivalence.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    transLR_rec and transLR, by induction on the first derivation and
    inversion of the second; and McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3, its
    per_univ_elem_trans and per_elem_trans, with the lower levels by
    well-founded induction on the level.
    The proof is D3's MLTTUniverses.LogicalRelation.Transitivity, with
    the cases of unit, booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses Arith.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry TransitivityCases.
From Loquat.LibLogRel Require Import LogRelUnitBoolSumTransProp.
From Loquat.LibLogRel Require Import LogRelTransitivityParamProp
  LogRelTransitivityPartsProp.

Section Transitivity.
  Context `{GenericTypingProperties}.

  (** The facts of D5's booleans and injections that LibLogRel's
      LogRelUnitBoolSumTransProp takes: weak-head normal, not neutral,
      the injections injective and distinct. *)
  Let whne_tTrue : whne tTrue -> False.
  Proof. intros w; inversion w. Qed.
  Let whne_tFalse : whne tFalse -> False.
  Proof. intros w; inversion w. Qed.
  Let whne_tInl A B a : whne (tInl A B a) -> False.
  Proof. intros w; inversion w. Qed.
  Let whne_tInr A B b : whne (tInr A B b) -> False.
  Proof. intros w; inversion w. Qed.
  Let tInl_inj A A' B B' a a' :
    tInl A B a = tInl A' B' a' -> A = A' /\ B = B' /\ a = a'.
  Proof. intros e; injection e; auto. Qed.
  Let tInr_inj A A' B B' b b' :
    tInr A B b = tInr A' B' b' -> A = A' /\ B = B' /\ b = b'.
  Proof. intros e; injection e; auto. Qed.
  Let tInl_tInr A A' B B' a b : tInl A B a = tInr A' B' b -> False.
  Proof. discriminate. Qed.

  (** LibLogRel's statement of transitivity for one derivation, and its
      factor lemma, at this system's relation. *)
  Local Notation TransAt := (LogRelTransitivityPartsProp.TransAt LogRel).
  Local Notation param_trans := (LogRelTransitivityPartsProp.param_trans LogRel
    (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')
    (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel_right h h')
    (fun _ _ _ _ _ h => LogRel_sym h)
    (fun _ _ _ _ _ _ h e => LR_rel_equiv h e)).

  Lemma neR_whnf {Γ A B} (neA : neRedTy Γ A B) :
    whnf (tEl (neRedTy_tyR Γ A B neA)).
  Proof.
    constructor; constructor;
      [eapply convneu_whne, neRedTy_neR|apply neRedTy_liftR].
  Qed.

  (** The reduction of the right type that a derivation's case gives;
      Irrelevance's [pose_left_red] gives that of the left type. *)
  Ltac pose_right_red H r :=
    lazymatch type of H with
    | neRedTy _ _ _ => pose proof (neRedTy_redR _ _ _ H) as r
    | ParamRedTy _ _ _ _ => pose proof (redR _ _ _ _ H) as r
    | IdRedTy _ _ _ => pose proof (IdRedTy_redR _ _ _ H) as r
    | SumRedTy _ _ _ => pose proof (SumRedTy_redR _ _ _ H) as r
    end.

  (** Two reductions of one type to weak-head normal forms agree. *)
  Ltac same_whnf r r' e :=
    lazymatch type of r with [_ |- _ :⤳*: ?X] =>
    lazymatch type of r' with [_ |- _ :⤳*: ?Y] =>
      assert (e : X = Y) by (eapply redtywf_det;
        [solve [constructor|apply ne_whnf|apply neR_whnf]
        |solve [constructor|apply ne_whnf|apply neR_whnf]|exact r|exact r'])
    end end.

  (** ** Transitivity at one level, given it below *)

  Lemma LR_trans {l} :
    (forall j, j < l -> forall Γ A B R, LogRel j Γ A B R -> TransAt j Γ A B R) ->
    forall Γ A B R, LR l (LogRelBelow l) Γ A B R -> TransAt l Γ A B R.
  Proof.
    intros hlow Γ A B R h; unfold LogRelTransitivityPartsProp.TransAt, LogRel.
    induction h as [Γ A B R [j hj redA redB] hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R ΣA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R IA RT hT ihT hPER hlhs hrhs hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R SA RL RR hL ihL hR ihR hE];
      intros l' C R' h';
      try pose_right_red neA rR; try pose_right_red ΠA rR;
      try pose_right_red ΣA rR; try pose_right_red IA rR;
      try pose_right_red SA rR;
      destruct h' as [???? [j' hj' redB' redC] hE'
      |???? neB hE'
      |???? ΠB RA' RB' hdom' hcod' hE'
      |???? ΣB RA' RB' hdom' hcod' hE'
      |???? [redB' redC] hE'|???? [redB' redC] hE'
      |???? IB RT' hT' hPER' hlhs' hrhs' hE'
      |???? [redB' redC] hE'|???? [redB' redC] hE'
      |???? SB RL' RR' hL' hR' hE'];
      try pose_left_red neB rL'; try pose_left_red ΠB rL';
      try pose_left_red ΣB rL'; try pose_left_red IB rL';
      try pose_left_red SB rL'.
    (* Mismatched shapes: [B] reduces to two distinct weak-head normal
       forms. *)
    all: try solve [exfalso; first [same_whnf redB redB' e
      |same_whnf redB rL' e|same_whnf rR redB' e|same_whnf rR rL' e];
      discriminate e].
    (* Π and Σ: the composed type's parts by [param_trans]. *)
    3: { same_whnf rR rL' e; injection e as eD eC; symmetry in eD, eC.
      destruct (param_trans ΠA ΠB RA RA' RB RB' eD eC hdom ihdom hcod ihcod
        hdom' hcod') as [hP [hdomAC hcodAC]].
      pose (ΠAC := ParamRedTy_trans ΠA ΠB eD eC).
      assert (hAC : RelEquiv (PiRedTmEq ΠA RA RB) (PiRedTmEq ΠAC RA RB)).
      { intros t u; split; [apply (PiRedTmEq_irrel_impl ΠA ΠAC RA RA RB RB)
          |apply (PiRedTmEq_irrel_impl ΠAC ΠA RA RA RB RB)];
          try reflexivity; intros; apply RelEquiv_refl. }
      split.
      - apply (LRPi _ _ ΠAC RA RB hdomAC hcodAC).
        eapply RelEquiv_trans; [exact hE|exact hAC].
      - intros t u v htu huv; apply hE, hAC; apply hE in htu; apply hE' in huv.
        exact (PiRedTmEq_trans ΠA ΠB eD eC RA RA' RB RB' hP htu huv). }
    3: { same_whnf rR rL' e; injection e as eD eC; symmetry in eD, eC.
      destruct (param_trans ΣA ΣB RA RA' RB RB' eD eC hdom ihdom hcod ihcod
        hdom' hcod') as [hP [hdomAC hcodAC]].
      pose (ΣAC := ParamRedTy_trans ΣA ΣB eD eC).
      assert (hAC : RelEquiv (SigRedTmEq ΣA RA RB) (SigRedTmEq ΣAC RA RB)).
      { intros t u; split; [apply (SigRedTmEq_irrel_impl ΣA ΣAC RA RA RB RB)
          |apply (SigRedTmEq_irrel_impl ΣAC ΣA RA RA RB RB)];
          try reflexivity; intros; apply RelEquiv_refl. }
      split.
      - apply (LRSig _ _ ΣAC RA RB hdomAC hcodAC).
        eapply RelEquiv_trans; [exact hE|exact hAC].
      - intros t u v htu huv; apply hE, hAC; apply hE in htu; apply hE' in huv.
        exact (SigRedTmEq_trans ΣA ΣB eD eC RA RA' RB RB' hP
          (cod_conv ΣA RA RB hcod) htu huv). }
    (* Natural numbers and the empty type. *)
    3: { split; [apply (LRNat _ _
        {| NatRedTy_redL := redA; NatRedTy_redR := redC |}); exact hE|].
      intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
      exact (NatRedTmEq_trans htu huv). }
    3: { split; [apply (LREmpty _ _
        {| EmptyRedTy_redL := redA; EmptyRedTy_redR := redC |}); exact hE|].
      intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
      exact (EmptyRedTmEq_trans htu huv). }
    (* Identity types: the carriers compose by induction. *)
    3: { same_whnf rR rL' e.
      assert (e' : IdRedTy_outTy IB =
        tId (IdRedTy_tyR IA) (IdRedTy_lhsR IA) (IdRedTy_rhsR IA))
        by (unfold IdRedTy_outTy; symmetry; exact e).
      injection e as eT ex ey; rewrite <- eT in hT'.
      destruct (ihT l' _ _ hT') as [hTAC hTtr].
      assert (hRT : RelEquiv RT' RT)
        by (apply RelEquiv_sym; exact (LogRel_irrel_right hTAC hT')).
      destruct (escape hT) as [[_ _ hty]].
      pose (IAC := IdRedTy_trans IA IB e').
      assert (hAC : RelEquiv (IdRedTmEq IA RT) (IdRedTmEq IAC RT))
        by (intros t u; split; [apply (IdRedTmEq_irrel_impl IA IAC RT RT)
          |apply (IdRedTmEq_irrel_impl IAC IA RT RT)];
          try reflexivity; apply RelEquiv_refl).
      split.
      - apply (LRId _ _ IAC RT hTAC hPER).
        + cbn; eapply hTtr; [exact hlhs|]; rewrite ex; exact hlhs'.
        + cbn; eapply hTtr; [exact hrhs|]; rewrite ey; exact hrhs'.
        + eapply RelEquiv_trans; [exact hE|exact hAC].
      - intros t u v htu huv; apply hE, hAC; apply hE in htu; apply hE' in huv.
        exact (IdRedTmEq_trans IA IB e' RT RT' hPER hRT hlhs hrhs hty htu huv). }
    (* The unit type and booleans. *)
    3: { split; [apply (LRUnit _ _
        {| UnitRedTy_redL := redA; UnitRedTy_redR := redC |}); exact hE|].
      intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
      exact (UnitRedTmEq_trans htu huv). }
    3: { split; [apply (LRBool _ _
        {| BoolRedTy_redL := redA; BoolRedTy_redR := redC |}); exact hE|].
      intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
      exact (BoolRedTmEq_trans whnf_tTrue whnf_tFalse whne_tTrue whne_tFalse
        htu huv). }
    (* Sums: the summands compose by induction. *)
    3: { same_whnf rR rL' e.
      assert (e' : SumRedTy_outTy SB =
        tSum (SumRedTy_lhsR SA) (SumRedTy_rhsR SA))
        by (unfold SumRedTy_outTy; symmetry; exact e).
      injection e as eL eR; rewrite <- eL in hL'; rewrite <- eR in hR'.
      destruct (ihL l' _ _ hL') as [hLAC hLtr].
      destruct (ihR l' _ _ hR') as [hRAC hRtr].
      pose (SAC := SumRedTy_trans SA SB e').
      assert (hAC : RelEquiv (SumRedTmEq SA RL RR) (SumRedTmEq SAC RL RR))
        by (intros t u; split;
          [apply (SumRedTmEq_irrel_impl SA SAC RL RL RR RR)
          |apply (SumRedTmEq_irrel_impl SAC SA RL RL RR RR)];
          try reflexivity; apply RelEquiv_refl).
      split.
      - apply (LRSum _ _ SAC RL RR hLAC hRAC).
        eapply RelEquiv_trans; [exact hE|exact hAC].
      - intros t u v htu huv; apply hE, hAC; apply hE in htu; apply hE' in huv.
        exact (SumRedTmEq_trans (@whnf_tInl) (@whnf_tInr) whne_tInl whne_tInr
          tInl_inj tInr_inj tInl_tInr SA SB e' RL RR RL' RR' hLtr hRtr htu huv). }
    (* Universes: the codes' decodings compose at the lower level. *)
    - cbn in hE, hE'; same_whnf redB redB' e; injection e as <-.
      rewrite (LogRelBelow_lt l j hj) in hE.
      rewrite (LogRelBelow_lt l' j hj') in hE'.
      split.
      + apply (LRU {| URedTy_level := j; URedTy_lt := hj;
          URedTy_redL := redA; URedTy_redR := redC |}); cbn.
        rewrite (LogRelBelow_lt l j hj); exact hE.
      + intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
        eapply URedTmEq_trans; [|exact htu|exact huv].
        intros A1 B1 C1 R1 R2 h1 h2; exists R1.
        exact (proj1 (hlow j hj _ _ _ _ h1 j _ _ h2)).
    (* Neutral types. *)
    - same_whnf rR rL' e; injection e as eN.
      split.
      + apply (LRne _ _ (neRedTy_trans neA neB (eq_sym eN))); exact hE.
      + intros t u v htu huv; apply hE; apply hE in htu; apply hE' in huv.
        eapply neRedTmEq_trans; [|exact htu|exact huv].
        unfold neRedTy_ty; rewrite <- eN; symmetry; apply neRedTy_eq.
  Qed.

  (** ** Transitivity *)

  Theorem LogRel_trans {l l' Γ A B C R R'} :
    LogRel l Γ A B R -> LogRel l' Γ B C R' ->
    LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).
  Proof.
    intros h h'; revert Γ A B R h l' C R' h'.
    induction l as [l ih] using lt_wf_ind.
    intros Γ A B R h; apply (LR_trans (l := l)); [|exact h].
    intros j hj Γ' A' B' R' h0; exact (ih j hj Γ' A' B' R' h0).
  Qed.

  Lemma RedTyEq_trans {l l' Γ A B C} :
    [Γ ||-<l> A ≅ B] -> [Γ ||-<l'> B ≅ C] -> [Γ ||-<l> A ≅ C].
  Proof.
    intros [R h] [R' h']; exists R; exact (proj1 (LogRel_trans h h')).
  Qed.

  (** The term relation of a type related to itself is a partial
      equivalence. *)
  Lemma LogRel_tm_trans {l Γ A R t u v} :
    LogRel l Γ A A R -> R t u -> R u v -> R t v.
  Proof. intros h; exact (proj2 (LogRel_trans h h) t u v). Qed.

  Lemma LogRel_PER {l Γ A R} : LogRel l Γ A A R -> RelationClasses.PER R.
  Proof.
    intros h; split.
    - intros t u; exact (LogRel_tm_sym h).
    - intros t u v; exact (LogRel_tm_trans h).
  Qed.

  Lemma RedTmEq_trans {l Γ t u v A} :
    [Γ ||-<l> t ≅ u : A] -> [Γ ||-<l> u ≅ v : A] -> [Γ ||-<l> t ≅ v : A].
  Proof.
    intros [R [h hR]] huv; exists R; split; [exact h|].
    exact (LogRel_tm_trans h hR (LogRel_irrel_tm huv h)).
  Qed.

End Transitivity.
