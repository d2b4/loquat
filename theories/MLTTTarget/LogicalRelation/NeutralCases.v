(** Reflection of neutrals into D5's logical relation, as a property of
    a term relation, and the cases of the relation but Π, Σ, unit,
    booleans and sums: the decodings of neutral codes are reducible
    types, and convertible neutrals are related by the term relations of
    universes, neutral types, natural numbers, the empty type and
    identity types.

    Reflection is stated for neutrals that are not lifts. The decoding
    of a lifted neutral code reduces to the decoding of the code, whose
    neutral conversion a reducible neutral type records, and the generic
    interface cannot recover it from that of the lift. Reflection never
    builds a lift, so the side condition costs nothing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: neu, neU,
    reflect, reflect_U, reflect_ne, reflect_Nat, reflect_Empty and
    reflect_Id.

    The file is D3's MLTTUniverses.LogicalRelation.NeutralCases,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Reduction, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.

Section NeutralCases.
  Context `{GenericTypingProperties}.

  (** [R] reflects the neutrals of [A] that are not lifts. *)
  Definition Reflects (Γ : context) (A : term) (R : term -> term -> Prop)
    : Prop :=
    forall n n', isLift n = false -> isLift n' = false ->
      [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> R n n'.

  (** ** Neutral types *)

  (** The decodings of convertible neutral codes that are not lifts are
      reducible at every level. *)
  Definition neRedTy_neu {Γ a a' j} :
    isLift a = false -> isLift a' = false ->
    [Γ |- a : U j] -> [Γ |- a' : U j] -> [Γ |- a ~ a' : U j] ->
    neRedTy Γ (tEl a) (tEl a').
  Proof.
    intros la la' ha ha' h.
    refine {| neRedTy_tyL := a; neRedTy_tyR := a';
      neRedTy_levelL := j; neRedTy_levelR := j |}.
    - exact (redtywf_refl (wft_el ha)).
    - exact (redtywf_refl (wft_el ha')).
    - exact la.
    - exact la'.
    - etransitivity; [exact h|symmetry; exact h].
    - etransitivity; [symmetry; exact h|exact h].
    - apply (convty_el (l := j)); apply convtm_convneu; [constructor|exact h].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma LR_neu {l rec Γ a a' j} :
    isLift a = false -> isLift a' = false ->
    [Γ |- a : U j] -> [Γ |- a' : U j] -> [Γ |- a ~ a' : U j] ->
    LR l rec Γ (tEl a) (tEl a') (neRedTmEq Γ (tEl a)).
  Proof.
    intros la la' ha ha' h.
    exact (LRne _ _ (neRedTy_neu la la' ha ha' h) (RelEquiv_refl _)).
  Qed.

  (** ** Universes *)

  Lemma URedTmEq_reflect {l j Γ A} :
    j < l -> [Γ |- A :⤳*: U j] ->
    Reflects Γ A (URedTmEq (LogRelBelow l j) j Γ).
  Proof.
    intros hj redA n n' ln ln' tyn tyn' h.
    assert (hAU : [Γ |- A ≅ U j])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_uni, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hAU) as hn; pose proof (ty_conv tyn' hAU) as hn'.
    pose proof (convneu_conv h hAU) as hc.
    constructor.
    - intros k.
      pose proof (convneu_lifts k hc) as hck.
      apply (Build_UCodeEq _ _ _ _
        {| URedTm_te := lifts k n; URedTm_red := redtmwf_refl (ty_lifts k hn);
           URedTm_code := NeCode (convneu_whne hck) |}
        {| URedTm_te := lifts k n'; URedTm_red := redtmwf_refl (ty_lifts k hn');
           URedTm_code := NeCode (convneu_whne (symmetry hck)) |}).
      cbn; apply convtm_convneu; [constructor|exact hck].
    - intros k m; exists (neRedTmEq Γ (tEl n)); rewrite (LogRelBelow_lt l j hj).
      eapply LogRel_redSubst_right; [eapply LogRel_redSubst|].
      + exact (LR_neu ln ln' hn hn' hc).
      + exact (redty_elLifts k hn (convneu_whne hc)).
      + exact (redty_elLifts m hn' (convneu_whne (symmetry hc))).
  Qed.

  (** ** Neutral types, natural numbers, the empty type and identity
      types *)

  Lemma neRedTmEq_reflect {Γ A B} (neA : neRedTy Γ A B) :
    Reflects Γ A (neRedTmEq Γ (neRedTy_ty neA)).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (red_whnf_conv (neRedTy_redL _ _ _ neA) (neRedTy_eq _ _ _ neA))
      as hA.
    apply (Build_neRedTmEq _ _ _ _ n n').
    - exact (redtmwf_refl (ty_conv tyn hA)).
    - exact (redtmwf_refl (ty_conv tyn' hA)).
    - exact (convneu_conv h hA).
  Qed.

  Lemma NatRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: tNat] -> Reflects Γ A (NatRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ tNat])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_nat, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_NatRedTmEq _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - apply convtm_convneu; [constructor|exact hc].
    - constructor; assumption.
  Qed.

  Lemma EmptyRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: tEmpty] -> Reflects Γ A (EmptyRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ tEmpty])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_empty, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |exact hn|exact hn'|exact (convneu_conv h hA)].
  Qed.

  Lemma IdRedTmEq_reflect {Γ A B} (IA : IdRedTy Γ A B) RT :
    Reflects Γ A (IdRedTmEq IA RT).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (red_whnf_conv (IdRedTy_redL _ _ _ IA) (IdRedTy_eq _ _ _ IA))
      as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')| |].
    - apply convtm_convneu; [constructor|exact hc].
    - constructor; assumption.
  Qed.

End NeutralCases.
