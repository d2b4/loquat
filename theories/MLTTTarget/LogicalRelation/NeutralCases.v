(** Reflection of neutrals into D5's logical relation, as a property of
    a term relation, and the cases of the relation but Π, Σ, unit,
    booleans and sums: the decodings of neutral codes are reducible
    types, and convertible neutrals are related by the term relations of
    universes. Those of neutral types, natural numbers, the empty type
    and identity types, generic over the terms, are
    LibLogRel.LogRelNeutralCasesProp's, abbreviated here at this
    system's formers, and the property is
    LibLogRel.LogRelNeutralParamProp's.

    Reflection is stated for neutrals that are not lifts. The decoding
    of a lifted neutral code reduces to the decoding of the code, whose
    neutral conversion a reducible neutral type records, and the generic
    interface cannot recover it from that of the lift. Reflection never
    builds a lift, so the side condition costs nothing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: neu, neU,
    reflect and reflect_U.

    The file is D3's MLTTUniverses.LogicalRelation.NeutralCases,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.
From Loquat.LibLogRel Require LogRelNeutralParamProp LogRelNeutralCasesProp.

(** [R] reflects the neutrals of [A] that are not lifts: LibLogRel's
    property, at this system's test for a lift. *)
Notation Reflects := (LogRelNeutralParamProp.Reflects isLift).

(** LibLogRel's reflection at neutral types, natural numbers, the
    empty type and identity types, at this system's formers. *)
Notation neRedTmEq_reflect := LogRelNeutralCasesProp.neRedTmEq_reflect.
Notation NatRedTmEq_reflect := (LogRelNeutralCasesProp.NatRedTmEq_reflect (isLift := isLift)
  NatPos (fun _ h => convty_nat h)).
Notation EmptyRedTmEq_reflect := (LogRelNeutralCasesProp.EmptyRedTmEq_reflect (isLift := isLift)
  (fun _ h => convty_empty h)).
Notation IdRedTmEq_reflect := (LogRelNeutralCasesProp.IdRedTmEq_reflect (isLift := isLift)
  (fun _ _ _ => IdPos)).

Section NeutralCases.
  Context `{GenericTypingProperties}.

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

End NeutralCases.
