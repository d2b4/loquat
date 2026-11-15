(** The cases of the transitivity of the Prop-valued logical relations
    of D3 and D5 at neutral types, natural numbers, the empty type and
    identity types, generic over the terms: the data of two cases
    composed, and their term relations composed. The universes' cases,
    which reduce each system's codes, and the closure of each relation
    under equivalence of term relations stay in the systems'
    LogicalRelation/TransitivityCases.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    transLRne, transNatRedTmEq, transIdPropEq and transIdRedTmEq. Moved
    here from the copies of D3's LogicalRelation/TransitivityCases.v in
    MLTTUniverses and MLTTTarget, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers TermFormerLaws JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties GenericDeterminism
  LogRelPreludeProp LogRelNeutralProp LogRelNatProp LogRelEmptyProp LogRelIdProp
  LogRelTransitivityParamProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section TransitivityCases.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {isType whne : term -> Type} {red : term -> term -> Set}
    (* in Set, where the systems' instances of the universe polymorphic
       class WhTermLaws are *)
    {whnf : term -> Set}
    {U : nat -> term} {El : term -> term} {isLift : term -> bool} {Nat Empty : term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WhRedLaws isType whnf whne red} `{!WhTermLaws whnf} `{!TermFormerLaws whne}.

  Local Notation neRedTy := (neRedTy (El := El) (isLift := isLift) (U := U)).
  Local Notation NatRedTmEq := (NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation NatPropEq := (NatPropEq (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (Empty := Empty)).
  Local Notation IdRedTy := (IdRedTy (Id := Id)).
  Local Notation IdPropEq := (IdPropEq (Id := Id) (Refl := Refl)).
  Local Notation IdRedTmEq := (IdRedTmEq (Id := Id) (Refl := Refl)).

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
    { eapply redtmwf_whnf_det; [| |exact ru|exact ru'];
        apply whnf_of_whne; eapply convneu_whne;
        [symmetry; exact htu|exact huv]. }
    subst; apply Build_neRedTmEq with (termL := tL) (termR := tR');
      [exact rt|eapply redtmwf_conv; eassumption|].
    etransitivity; [exact htu|eapply convneu_conv; eassumption].
  Qed.

  (** ** Natural numbers and the empty type *)

  Lemma NatPropEq_whnf {Γ n n'} :
    NatPropEq Γ n n' -> inhabited (whnf n) /\ inhabited (whnf n').
  Proof.
    intros [|??|?? ?? hnn']; split; constructor;
      try solve [apply whnf_Zero | apply whnf_Succ].
    all: apply whnf_of_whne; first [exact (convneu_whne hnn')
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
        eapply redtmwf_whnf_det; eassumption. }
      subst; apply Build_NatRedTmEq with (nfL := nfL) (nfR := nfR');
        [exact rt|exact rv|etransitivity; eassumption|apply ih; exact hp'].
    - intros v hv; exact hv.
    - intros n n' h ih v hv; remember (Succ n') as s eqn:Es in hv.
      destruct hv as [|? n2 h2|? ? hn hn2 hnn2].
      + exfalso; exact (Zero_Succ Es).
      + rewrite <- (Succ_inj Es) in ih; apply succReq, ih, h2.
      + subst; exfalso; exact (whne_Succ (convneu_whne hnn2)).
    - intros n n' hn hn' hnn' v hv.
      pose proof (convneu_whne (symmetry hnn')) as w.
      inversion hv as [|? ? h2|? ? hn2 hv' hnv]; subst; try solve [destruct (whne_Zero w) | destruct (whne_Succ w)].
      constructor 3; [exact hn|exact hv'|etransitivity; eassumption].
  Qed.

  Lemma EmptyRedTmEq_trans {Γ t u v} :
    EmptyRedTmEq Γ t u -> EmptyRedTmEq Γ u v -> EmptyRedTmEq Γ t v.
  Proof.
    intros [nfL nfR rt ru ht hu htu] [nfL' nfR' ru' rv hu' hv huv].
    assert (e : nfR = nfL').
    { eapply redtmwf_whnf_det; [| |exact ru|exact ru'];
        apply whnf_of_whne; eapply convneu_whne;
        [symmetry; exact htu|exact huv]. }
    subst; apply Build_EmptyRedTmEq with (nfL := nfL) (nfR := nfR');
      try assumption.
    etransitivity; eassumption.
  Qed.

  (** ** Identity types *)

  Definition IdRedTy_trans {Γ A B C} (IA : IdRedTy Γ A B) (IB : IdRedTy Γ B C)
    (e : IdRedTy_outTy IB =
      Id (IdRedTy_tyR IA) (IdRedTy_lhsR IA) (IdRedTy_rhsR IA)) :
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
    intros [|?? ?? hnn']; split; constructor; try solve [apply whnf_Refl].
    all: apply whnf_of_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (symmetry hnn'))].
  Qed.

  Section Id.
    Context {Γ A B C} (IA : IdRedTy Γ A B) (IB : IdRedTy Γ B C)
      (e : IdRedTy_outTy IB =
        Id (IdRedTy_tyR IA) (IdRedTy_lhsR IA) (IdRedTy_rhsR IA))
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
      pose proof e as e'; unfold IdRedTy_outTy in e'; destruct (Id_inj e') as [[eT ex] ey].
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
        + exfalso; exact (whne_Refl (convneu_whne hnn3)).
      - pose proof (convneu_whne (symmetry hnn')) as w.
        inversion hp' as [| n2 n3 hn2 hn3 hnn3]; subst; [destruct (whne_Refl w)|].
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
        eapply redtmwf_whnf_det; eassumption. }
      subst; apply Build_IdRedTmEq with (nfL := nfL) (nfR := nfR'); cbn.
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - eapply IdPropEq_trans; eassumption.
    Qed.

  End Id.

End TransitivityCases.
