(** Reducible eliminator of D5's binary sums: the eliminator applied to
    reducible arguments.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.Introductions.IdElim (after LogRel-Coq
    at commit 9ca549d, its IdElimRedEq), for the sums of
    MLTTTarget.LogicalRelation.Definition.Sum. Split from
    MLTTTarget.LogicalRelation.Introductions.Sum, whose injections it
    uses, as IdElim is split from Id.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Sum.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Sum.

Section SumElim.
  Context `{GenericTypingProperties}.

  (** The branches are open terms, so their reducibility is assumed at
      every reducible instance of their variable. *)
  Theorem RedTmEq_sumElim {l Γ A A' B B' P P' hl hl' hr hr' s s'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] ->
    [Γ ,, tSum A B |- P] -> [Γ ,, tSum A' B' |- P'] ->
    [Γ ,, tSum A B |- P ≅ P'] ->
    (forall m m', [Γ ||-<l> m ≅ m' : tSum A B] ->
      [Γ ||-<l> P[m..] ≅ P'[m'..]]) ->
    [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, A' |- hl' : P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    (forall a a', [Γ ||-<l> a ≅ a' : A] ->
      [Γ ||-<l> hl[a..] ≅ hl'[a'..] : P[(tInl A B a)..]]) ->
    [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B' |- hr' : P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    (forall b b', [Γ ||-<l> b ≅ b' : B] ->
      [Γ ||-<l> hr[b..] ≅ hr'[b'..] : P[(tInr A B b)..]]) ->
    [Γ ||-<l> s ≅ s' : tSum A B] ->
    [Γ ||-<l> tSumElim A B P hl hr s ≅ tSumElim A' B' P' hl' hr' s' :
      P[s..]].
  Proof.
    intros hA hB tyP tyP' cPP' hPQ tyhl tyhl' chl hhl tyhr tyhr' chr hhr
      hss'.
    assert (hPP : forall m m', [Γ ||-<l> m ≅ m' : tSum A B] ->
      [Γ ||-<l> P[m..] ≅ P[m'..]]).
    { intros m m' hm; exact (RedTyEq_trans (hPQ _ _ hm)
        (RedTyEq_sym (hPQ _ _ (RedTmEq_refl_l (RedTmEq_sym hm))))). }
    pose proof (RedTyEq_sum (RedTyEq_refl_l hA) (RedTyEq_refl_l hB)) as hS.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTyEq hB) as [[wfB wfB' cB]].
    pose proof (convty_sum cA cB) as cS.
    (** The weak-head normal forms of [s] and [s']. *)
    pose proof hss' as [R [h _]].
    destruct (LogRel_sum_inv h) as [SA [RL [RR [eA [eB _]]]]].
    pose proof (RedTmEq_sum_inv SA eA eB hss')
      as [nfL nfR redL redR cnf prop].
    assert (eO : SumRedTy_outTy SA = tSum A B)
      by (unfold SumRedTy_outTy; congruence).
    rewrite eO in redL, redR, cnf.
    assert (hnf : [Γ ||-<l> nfL ≅ nfR : tSum A B]).
    { apply (RedTmEq_sum_intro SA eA eB hS).
      exists nfL nfR; try rewrite eO; [| | |exact prop].
      - apply redtmwf_refl, (tmr_wf_r redL).
      - apply redtmwf_refl, (tmr_wf_r redR).
      - exact cnf. }
    assert (hsnf : [Γ ||-<l> s ≅ nfL : tSum A B]).
    { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
      eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, (tmr_wf_r redR). }
    clear cnf.
    destruct (escape_RedTyEq (hPQ _ _ hss')) as [[_ _ cPs]].
    destruct (escape_RedTyEq (hPQ _ _ hnf)) as [[_ _ cPnf]].
    (** It suffices to relate the eliminations of the normal forms. *)
    enough (hcore : [Γ ||-<l> tSumElim A B P hl hr nfL ≅
      tSumElim A' B' P' hl' hr' nfR : P[nfL..]]).
    { eapply RedTmEq_redSubst.
      - eapply RedTmEq_conv; [exact (hPP _ _ hsnf)|exact hcore].
      - eapply redtm_sumElim; try eassumption; exact (tmr_wf_red redL).
      - eapply redtm_conv;
          [eapply redtm_sumElim; try eassumption|symmetry; exact cPs].
        eapply redtm_conv; [exact (tmr_wf_red redR)|exact cS]. }
    clear hss' hsnf cPs.
    destruct prop as [A0 A1 B0 B1 a a' wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 ha
      |A0 A1 B0 B1 b b' wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 hb
      |n n' tyn tyn' cnn'].
    (** Injections: both eliminations reduce to the branches. *)
    - rewrite ?eA, ?eB in *; cbn in ha.
      destruct (escape_RedTmEq ha) as [[tya tya' _]].
      pose proof (RedTmEq_inl_gen hS wfA wfA0 wfB wfB0 (lrefl cA)
        cA0 (lrefl cB) cB0 (RedTmEq_refl_l ha)) as hin.
      pose proof (RedTmEq_conv (hPP _ _ (RedTmEq_sym hin))
        (hhl _ _ ha)) as hhl0.
      eapply RedTmEq_redSubst; [exact hhl0| |].
      + eapply redtm_sumElimInl; eassumption.
      + eapply redtm_conv; [eapply redtm_sumElimInl; try eassumption|].
        * etransitivity; [symmetry|]; eassumption.
        * etransitivity; [symmetry|]; eassumption.
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
    - rewrite ?eA, ?eB in *; cbn in hb.
      destruct (escape_RedTmEq hb) as [[tyb tyb' _]].
      pose proof (RedTmEq_inr_gen hS wfA wfA0 wfB wfB0 (lrefl cA)
        cA0 (lrefl cB) cB0 (RedTmEq_refl_l hb)) as hin.
      pose proof (RedTmEq_conv (hPP _ _ (RedTmEq_sym hin))
        (hhr _ _ hb)) as hhr0.
      eapply RedTmEq_redSubst; [exact hhr0| |].
      + eapply redtm_sumElimInr; eassumption.
      + eapply redtm_conv; [eapply redtm_sumElimInr; try eassumption|].
        * etransitivity; [symmetry|]; eassumption.
        * etransitivity; [symmetry|]; eassumption.
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
    (** Neutral normal forms: the eliminations are neutral. *)
    - rewrite eO in tyn, tyn', cnn'.
      apply RedTmEq_neu; [exact (RedTyEq_refl_l (hPP _ _ hnf))
        |reflexivity|reflexivity| | | ].
      + eapply ty_sumElim; eassumption.
      + eapply ty_conv; [eapply ty_sumElim; try eassumption|].
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
      + eapply convneu_sumElim; eassumption.
  Qed.

End SumElim.
