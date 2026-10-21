(** Reducible eliminator of D5's identity types: J applied to reducible
    arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    idElimPropCongRed and idElimCongRed.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.IdElim,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Id.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Id.

Section IdElim.
  Context `{GenericTypingProperties}.

  Theorem RedTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
    [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
    (forall z z' f f', [Γ ||-<l> z ≅ z' : A] ->
      [Γ ||-<l> f ≅ f' : tId A x z] ->
      [Γ ||-<l> P[f .: z..] ≅ P'[f' .: z'..]]) ->
    [Γ ||-<l> hr ≅ hr' : P[tRefl A x .: x..]] ->
    [Γ ||-<l> y ≅ y' : A] -> [Γ ||-<l> e ≅ e' : tId A x y] ->
    [Γ ||-<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    intros hA hxx' tyP tyP' cPP' hPQ hhr hyy' hee'.
    pose proof (RedTmEq_refl_l hxx') as hx.
    pose proof (RedTmEq_refl_l hyy') as hy.
    pose proof (RedTyEq_refl_l hA) as hAA.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTmEq hxx') as [[tyx tyx0 cxx']].
    destruct (escape_RedTmEq hyy') as [[tyy tyy0 cyy']].
    destruct (escape_RedTmEq hhr) as [[tyhr tyhr0 chr]].
    (** The motive on the left at reducibly equal arguments. *)
    assert (hPP : forall z z' f f', [Γ ||-<l> z ≅ z' : A] ->
      [Γ ||-<l> f ≅ f' : tId A x z] ->
      [Γ ||-<l> P[f .: z..] ≅ P[f' .: z'..]]).
    { intros z z' f f' hz hf.
      eapply RedTyEq_trans; [exact (hPQ _ _ _ _ hz hf)|apply RedTyEq_sym].
      apply hPQ; [exact (RedTmEq_refl_l (RedTmEq_sym hz))|].
      exact (RedTmEq_refl_l (RedTmEq_sym
        (RedTmEq_conv (RedTyEq_Id hAA hx (RedTmEq_sym hz)) hf))). }
    destruct (escape_RedTyEq (hPQ _ _ _ _ hxx' (RedTmEq_refl hA hxx')))
      as [[_ _ cPr]].
    assert (tyx' : [Γ |- x' : A']) by (eapply ty_conv; eassumption).
    assert (tyy' : [Γ |- y' : A']) by (eapply ty_conv; eassumption).
    assert (tyhr' : [Γ |- hr' : P'[tRefl A' x' .: x'..]])
      by (eapply ty_conv; eassumption).
    clear tyx0 tyy0 tyhr0.
    (** The weak-head normal forms of [e] and [e']. *)
    pose proof hee' as [R [h _]].
    destruct (LogRel_Id_inv h) as [IA [RT [eT [ex [ey _]]]]].
    pose proof (RedTmEq_Id_inv IA eT ex ey hee')
      as [nfL nfR redL redR cnf prop].
    assert (eO : IdRedTy_outTy IA = tId A x y)
      by (unfold IdRedTy_outTy; congruence).
    rewrite eO in redL, redR, cnf.
    assert (hnf : [Γ ||-<l> nfL ≅ nfR : tId A x y]).
    { apply (RedTmEq_Id_intro IA eT ex ey (ex_intro _ R h)).
      exists nfL nfR; try rewrite eO; [| | |exact prop].
      - apply redtmwf_refl, (tmr_wf_r redL).
      - apply redtmwf_refl, (tmr_wf_r redR).
      - exact cnf. }
    assert (htnf : [Γ ||-<l> e ≅ nfL : tId A x y]).
    { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
      eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, (tmr_wf_r redR). }
    clear cnf.
    destruct (escape_RedTyEq (hPQ _ _ _ _ hyy' hee')) as [[_ _ cPe]].
    destruct (escape_RedTyEq (hPQ _ _ _ _ hyy' hnf)) as [[_ _ cPnf]].
    destruct (escape_RedTyEq (RedTyEq_Id hA hxx' hyy')) as [[_ _ cId]].
    (** It suffices to relate the eliminations of the normal forms. *)
    enough (hcore : [Γ ||-<l> tIdElim A x P hr y nfL ≅
      tIdElim A' x' P' hr' y' nfR : P[nfL .: y..]]).
    { eapply RedTmEq_redSubst.
      - eapply RedTmEq_conv; [exact (hPP _ _ _ _ hy htnf)|exact hcore].
      - eapply redtm_idElim; try eassumption; exact (tmr_wf_red redL).
      - eapply redtm_conv;
          [eapply redtm_idElim; try eassumption|symmetry; exact cPe].
        eapply redtm_conv; [exact (tmr_wf_red redR)|exact cId]. }
    clear hee' htnf cPe.
    destruct prop as [A0 A1 z z' wfA0 wfA1 tyz0 tyz1 c0 c1 hxz hxz' hyz hyz'
      |n n' tyn tyn' cnn'].
    (** Neutral normal forms: the eliminations are neutral. *)
    2:{ rewrite eO in tyn, tyn', cnn'.
      apply RedTmEq_neu; [exact (RedTyEq_refl_l (hPQ _ _ _ _ hyy' hnf))
        |reflexivity|reflexivity| | | ].
      - eapply ty_IdElim; eassumption.
      - eapply ty_conv;
          [eapply ty_IdElim; try eassumption|symmetry; exact cPnf].
        eapply ty_conv; eassumption.
      - eapply convneu_IdElim; eassumption. }
    (** Reflexivities: both eliminations reduce to the branches. *)
    unfold IdRel in hxz, hxz', hyz, hyz'; rewrite ?eT, ?ex, ?ey in *.
    pose proof (RedTmEq_trans hyz (RedTmEq_sym hxz)) as hyx.
    assert (hrefl : [Γ ||-<l> tRefl A0 z ≅ tRefl A x : tId A x y]).
    { apply RedTmEq_refl_gen; try assumption.
      - exists R; exact h.
      - etransitivity; [exact cA|symmetry; exact cA]. }
    pose proof (RedTmEq_conv (hPP _ _ _ _ hyx hrefl) hhr) as hhr'.
    destruct (escape_RedTmEq hxz) as [[_ tyz cxz]].
    destruct (escape_RedTmEq hxz') as [[_ tyz' cxz']].
    destruct (escape_RedTmEq hyx) as [[_ _ cyx]].
    assert (tyzA' : [Γ |- z' : A']) by (eapply ty_conv; eassumption).
    assert (cA1 : [Γ |- A' ≅ A1])
      by (etransitivity; [symmetry|]; eassumption).
    assert (cxy' : [Γ |- x' ≅ y' : A']).
    { eapply convtm_conv; [|exact cA].
      etransitivity; [symmetry; exact cxx'|].
      etransitivity; [symmetry; exact cyx|exact cyy']. }
    assert (cxz'' : [Γ |- x' ≅ z' : A']).
    { eapply convtm_conv; [|exact cA].
      etransitivity; [symmetry; exact cxx'|exact cxz']. }
    eapply RedTmEq_redSubst; [exact hhr'| |].
    - eapply redtm_idElimRefl; try eassumption.
      symmetry; exact cyx.
    - eapply redtm_conv; [eapply redtm_idElimRefl; eassumption|].
      symmetry; exact cPnf.
  Qed.

End IdElim.
