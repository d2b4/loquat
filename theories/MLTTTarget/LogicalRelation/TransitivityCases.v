(** The cases of the transitivity of D5's logical relation for
    universes, neutral types, natural numbers and the empty type: the
    data of two cases composed, and their term relations composed, and
    the same for identity types. Also
    the closure of the relation under equivalence of term relations.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    transLRne, transNatRedTmEq and transLRU, with the term relations of
    the lower levels composed by a hypothesis, and its transIdPropEq
    and transIdRedTmEq.
    The file is D3's MLTTUniverses.LogicalRelation.TransitivityCases,
    with the cases of unit, booleans and sums in LR_rel_equiv and its
    imports giving D5's terms and judgments; the other new cases are in
    MLTTTarget.LogicalRelation.TransitivityCasesUnitBoolSum.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section TransitivityCases.
  Context `{GenericTypingProperties}.

  (** Each case accepts any equivalent term relation. *)
  Lemma LR_rel_equiv {l rec Γ A B R R'} :
    LR l rec Γ A B R -> RelEquiv R R' -> LR l rec Γ A B R'.
  Proof.
    intros h hR; destruct h as [Γ A B R h|Γ A B R|Γ A B R|Γ A B R|Γ A B R
      |Γ A B R|Γ A B R|Γ A B R|Γ A B R|Γ A B R];
      [eapply (LRU h)|eapply LRne|eapply LRPi|eapply LRSig
      |eapply LRNat|eapply LREmpty|eapply LRId
      |eapply LRUnit|eapply LRBool|eapply LRSum]; try eassumption.
    all: eapply RelEquiv_trans; [apply RelEquiv_sym; exact hR|eassumption].
  Qed.

  (** ** Universes *)

  Lemma UCodeEq_trans {j Γ t u v} :
    UCodeEq j Γ t u -> UCodeEq j Γ u v -> UCodeEq j Γ t v.
  Proof.
    intros [rt ru htu] [ru' rv huv].
    assert (e : URedTm_te _ _ _ ru = URedTm_te _ _ _ ru').
    { eapply redtmwf_det; [apply isCode_whnf, URedTm_code
        |apply isCode_whnf, URedTm_code|apply URedTm_red|apply URedTm_red]. }
    apply Build_UCodeEq with (redL := rt) (redR := rv).
    etransitivity; [exact htu|rewrite e; exact huv].
  Qed.

  Lemma URedTmEq_trans {rec : RedRel} {j Γ t u v} :
    (forall A B C R R', rec Γ A B R -> rec Γ B C R' -> exists R'', rec Γ A C R'') ->
    URedTmEq rec j Γ t u -> URedTmEq rec j Γ u v -> URedTmEq rec j Γ t v.
  Proof.
    intros hrec [ctu rtu] [cuv ruv]; constructor.
    - intros n; exact (UCodeEq_trans (ctu n) (cuv n)).
    - intros n m; destruct (rtu n 0) as [R1 h1], (ruv 0 m) as [R2 h2].
      exact (hrec _ _ _ _ _ h1 h2).
  Qed.

  (** ** Neutral types *)

  Definition neRedTy_trans {Γ A B C} (h : neRedTy Γ A B) (h' : neRedTy Γ B C)
    (e : neRedTy_tyL _ _ _ h' = neRedTy_tyR _ _ _ h) : neRedTy Γ A C.
  Proof.
    refine {| neRedTy_tyL := neRedTy_tyL _ _ _ h ;
      neRedTy_tyR := neRedTy_tyR _ _ _ h' ;
      neRedTy_redL := neRedTy_redL _ _ _ h ;
      neRedTy_redR := neRedTy_redR _ _ _ h' ;
      neRedTy_liftL := neRedTy_liftL _ _ _ h ;
      neRedTy_liftR := neRedTy_liftR _ _ _ h' ;
      neRedTy_neL := neRedTy_neL _ _ _ h ;
      neRedTy_neR := neRedTy_neR _ _ _ h' ;
      neRedTy_eq := _ |}.
    etransitivity; [apply neRedTy_eq|rewrite <- e; apply neRedTy_eq].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma neRedTmEq_trans {Γ T T' t u v} :
    [Γ |- T' ≅ T] -> neRedTmEq Γ T t u -> neRedTmEq Γ T' u v ->
    neRedTmEq Γ T t v.
  Proof.
    intros hT [tL tR rt ru htu] [tL' tR' ru' rv huv].
    assert (e : tR = tL').
    { eapply redtmwf_det; [| |exact ru|exact ru'];
        constructor; eapply convneu_whne;
        [symmetry; exact htu|exact huv]. }
    subst; apply Build_neRedTmEq with (termL := tL) (termR := tR');
      [exact rt|eapply redtmwf_conv; eassumption|].
    etransitivity; [exact htu|eapply convneu_conv; eassumption].
  Qed.

  (** ** Natural numbers and the empty type *)

  Lemma NatPropEq_whnf {Γ n n'} :
    NatPropEq Γ n n' -> inhabited (whnf n) /\ inhabited (whnf n').
  Proof.
    intros [|??|?? ?? hnn']; split; constructor; try solve [constructor].
    all: apply whnf_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (symmetry hnn'))].
  Qed.

  Lemma NatRedTmEq_trans {Γ t u v} :
    NatRedTmEq Γ t u -> NatRedTmEq Γ u v -> NatRedTmEq Γ t v.
  Proof.
    intros h; revert v; revert t u h.
    apply (NatRedTmEq_mut_ind Γ
      (fun t u _ => forall v, NatRedTmEq Γ u v -> NatRedTmEq Γ t v)
      (fun t u _ => forall v, NatPropEq Γ u v -> NatPropEq Γ t v)).
    - intros t u nfL nfR rt ru htu hp ih v h2.
      inversion h2 as [? ? nfL' nfR' ru' rv huv hp']; subst.
      assert (e : nfR = nfL').
      { destruct (NatPropEq_whnf hp) as [_ [w]].
        destruct (NatPropEq_whnf hp') as [[w'] _].
        eapply redtmwf_det; eassumption. }
      subst; apply Build_NatRedTmEq with (nfL := nfL) (nfR := nfR');
        [exact rt|exact rv|etransitivity; eassumption|apply ih; exact hp'].
    - intros v hv; exact hv.
    - intros n n' h ih v hv; inversion hv as [|? n2 h2|? ? hn hn2 hnn2]; subst.
      + constructor; apply ih; exact h2.
      + exfalso; pose proof (convneu_whne hnn2) as w; inversion w.
    - intros n n' hn hn' hnn' v hv.
      pose proof (convneu_whne (symmetry hnn')) as w.
      inversion hv as [|? ? h2|? ? hn2 hv' hnv]; subst; try solve [inversion w].
      constructor 3; [exact hn|exact hv'|etransitivity; eassumption].
  Qed.

  Lemma EmptyRedTmEq_trans {Γ t u v} :
    EmptyRedTmEq Γ t u -> EmptyRedTmEq Γ u v -> EmptyRedTmEq Γ t v.
  Proof.
    intros [nfL nfR rt ru ht hu htu] [nfL' nfR' ru' rv hu' hv huv].
    assert (e : nfR = nfL').
    { eapply redtmwf_det; [| |exact ru|exact ru'];
        constructor; eapply convneu_whne;
        [symmetry; exact htu|exact huv]. }
    subst; apply Build_EmptyRedTmEq with (nfL := nfL) (nfR := nfR');
      try assumption.
    etransitivity; eassumption.
  Qed.

  (** ** Identity types *)

  Definition IdRedTy_trans {Γ A B C} (IA : IdRedTy Γ A B) (IB : IdRedTy Γ B C)
    (e : IdRedTy_outTy IB =
      tId (IdRedTy_tyR IA) (IdRedTy_lhsR IA) (IdRedTy_rhsR IA)) :
    IdRedTy Γ A C.
  Proof.
    refine {| IdRedTy_tyL := IdRedTy_tyL IA ; IdRedTy_tyR := IdRedTy_tyR IB ;
      IdRedTy_lhsL := IdRedTy_lhsL IA ; IdRedTy_lhsR := IdRedTy_lhsR IB ;
      IdRedTy_rhsL := IdRedTy_rhsL IA ; IdRedTy_rhsR := IdRedTy_rhsR IB ;
      IdRedTy_redL := IdRedTy_redL _ _ _ IA ;
      IdRedTy_redR := IdRedTy_redR _ _ _ IB ; IdRedTy_eq := _ |}.
    etransitivity; [apply IdRedTy_eq|].
    unfold IdRedTy_outTy in e; rewrite <- e; apply IdRedTy_eq.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma IdPropEq_whnf {Γ A B} {IA : IdRedTy Γ A B} {RT n n'} :
    IdPropEq IA RT n n' -> inhabited (whnf n) /\ inhabited (whnf n').
  Proof.
    intros [|?? ?? hnn']; split; constructor; try solve [constructor].
    all: apply whnf_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (symmetry hnn'))].
  Qed.

  Section Id.
    Context {Γ A B C} (IA : IdRedTy Γ A B) (IB : IdRedTy Γ B C)
      (e : IdRedTy_outTy IB =
        tId (IdRedTy_tyR IA) (IdRedTy_lhsR IA) (IdRedTy_rhsR IA))
      (RT RT' : term -> term -> Prop) (hPER : RelationClasses.PER RT)
      (hRT : RelEquiv RT' RT)
      (hlhs : RT (IdRedTy_lhsL IA) (IdRedTy_lhsR IA))
      (hrhs : RT (IdRedTy_rhsL IA) (IdRedTy_rhsR IA))
      (hty : [Γ |- IdRedTy_tyL IA ≅ IdRedTy_tyR IA]).

    Lemma IdRedTy_outTy_conv : [Γ |- IdRedTy_outTy IB ≅ IdRedTy_outTy IA].
    Proof. rewrite e; symmetry; apply IdRedTy_eq. Qed.

    Lemma IdPropEq_trans {t u v} :
      IdPropEq IA RT t u -> IdPropEq IB RT' u v ->
      IdPropEq (IdRedTy_trans IA IB e) RT t v.
    Proof.
      pose proof e as e'; unfold IdRedTy_outTy in e'; injection e' as eT ex ey.
      pose proof IdRedTy_outTy_conv as hconv.
      assert (hR : forall y x, RT y (IdRedTy_lhsR IA) -> RT' (IdRedTy_lhsL IB) x ->
        RT y x).
      { intros y x hy hx; rewrite ex in hx; apply hRT in hx.
        eapply RelationClasses.PER_Transitive; eassumption. }
      assert (hR' : forall y x, RT y (IdRedTy_rhsR IA) -> RT' (IdRedTy_rhsL IB) x ->
        RT y x).
      { intros y x hy hx; rewrite ey in hx; apply hRT in hx.
        eapply RelationClasses.PER_Transitive; eassumption. }
      intros hp hp'.
      destruct hp as [A' A'' x x' hA' hA'' hx hx' hc hc' hl hl' hr hr'
        |n n' hn hn' hnn'].
      - inversion hp' as [A2 A3 x2 x3 hA2 hA3 hx2 hx3 hc2 hc3 hl2 hl3 hr2 hr3
          |n2 n3 hn2 hn3 hnn3]; subst.
        + apply reflReq; cbn; try assumption.
          * etransitivity; [exact hty|rewrite <- eT; exact hc3].
          * apply (hR _ _ hlhs hl3).
          * apply (hR' _ _ hrhs hr3).
        + exfalso; pose proof (convneu_whne hnn3) as w; inversion w.
      - pose proof (convneu_whne (symmetry hnn')) as w.
        inversion hp' as [| n2 n3 hn2 hn3 hnn3]; subst; [inversion w|].
        apply neReq; cbn; [exact hn|eapply ty_conv; eassumption|].
        etransitivity; [exact hnn'|eapply convneu_conv; eassumption].
    Qed.

    Lemma IdRedTmEq_trans {t u v} :
      IdRedTmEq IA RT t u -> IdRedTmEq IB RT' u v ->
      IdRedTmEq (IdRedTy_trans IA IB e) RT t v.
    Proof.
      intros [nfL nfR rt ru htu hp] [nfL' nfR' ru' rv huv hp'].
      pose proof IdRedTy_outTy_conv as hconv.
      assert (e' : nfR = nfL').
      { destruct (IdPropEq_whnf hp) as [_ [w]].
        destruct (IdPropEq_whnf hp') as [[w'] _].
        eapply redtmwf_det; eassumption. }
      subst; apply Build_IdRedTmEq with (nfL := nfL) (nfR := nfR'); cbn.
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - eapply IdPropEq_trans; eassumption.
    Qed.

  End Id.

End TransitivityCases.
