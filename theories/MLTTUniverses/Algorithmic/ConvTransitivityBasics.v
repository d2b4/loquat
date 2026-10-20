(** Tools for the transitivity of D3's algorithmic conversion
    (MLTTUniverses.Algorithmic.ConvTransitivity): algorithmic
    derivations moved to a convertible context, the declarative facts
    that J's neutral conversion needs, the convertibility of the output
    types of chained neutral conversions, and a tactic discarding the
    cases of an inversion whose neutral is not one.

    Source: Written here, for MLTTUniverses.Algorithmic.ConvTransitivity,
    whose D2 counterpart, adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/Algorithmic/TypedConvPER.v at commit
    9ca549d, reads these facts off D2's bundled invariants.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTUniverses.Syntax.All,
    MLTTUniverses.GenericAll, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.DeclarativeInduction,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.TypingProperties.DeclarativeBoundaries,
    MLTTUniverses.TypingProperties.SubstitutionConv,
    MLTTUniverses.TypingProperties.Boundary,
    MLTTUniverses.TypingProperties.TypeConstructors,
    MLTTUniverses.TypingProperties.Stability,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.TypingProperties.TypeUniqueness,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.ConvConvBasics,
    MLTTUniverses.Algorithmic.ConvConv,
    MLTTUniverses.Algorithmic.ConvSymmetry.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors Stability ConvCtx
  TypeUniqueness.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvSoundness ConvConvBasics
  ConvConv ConvSymmetry.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Moving a derivation to a convertible context *)

Lemma algo_conv_ty_ctx {Γ Γ' A B} :
  [Γ |-[al] A ≅ B] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) -> [Γ' |-[al] A ≅ B].
Proof. intros d; exact (fst algo_conv_conv _ _ _ d _). Qed.

Lemma algo_conv_tm_ctx {Γ Γ' A t u} :
  [Γ |-[al] t ≅ u : A] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  [Γ' |-[al] t ≅ u : A].
Proof.
  intros d hΓ ht hu.
  apply (fst (snd (snd (snd (snd algo_conv_conv)))) _ _ _ _ d); tea.
  apply (stab_refl hΓ); destruct ht as [ht]; exact (boundary_tm ht).
Qed.

Lemma ctx_cons_conv {Γ A A'} :
  inhabited ([Γ |-[de] A ≅ A']) -> inhabited ([|-[de] Γ,, A ≅ Γ,, A']).
Proof.
  intros [c]; apply conv_ctx_cons_conv; [|now constructor].
  destruct (boundary_ty_conv_l c) as [wA].
  constructor; exact (ctx_refl _ (boundary_ty_ctx wA)).
Qed.

(** ** Facts about neutrals *)

(** The declarative facts that J's neutral conversion needs, read off
    the typing of both sides. *)
Lemma idElim_neu_facts {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
    [|-[de] (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅
      (Γ,, A'),, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0)],
    [Γ |-[de] P[e .: y..] ≅ P'[e' .: y'..]] &
    [× [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P],
       [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P'],
       [(Γ,, A'),, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |-[de] P'],
       [Γ |-[de] hr : P[tRefl A x .: x..]],
       [Γ |-[de] hr' : P'[tRefl A' x' .: x'..]],
       [Γ |-[de] hr' : P[tRefl A x .: x..]] &
       [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]]]]).
Proof.
  intros dE dP [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & eT)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wx' wP' wr' wy' we'] & _)].
  destruct (neu_red_sound dE ltac:(constructor; now eexists)
    ltac:(constructor; now eexists)) as [ce].
  destruct (boundary_tm_conv_l ce) as [he1], (boundary_tm_conv_r ce) as [he2].
  destruct (type_uniq he1 we) as [e1], (type_uniq he2 we') as [e2].
  destruct (id_ty_inj e1) as [[a1 x1 y1]], (id_ty_inj e2) as [[a2 x2 y2]].
  pose proof (cA := TypeTrans (TypeSym a1) a2).
  pose proof (cx := TermConv (TermTrans (TermSym x1) x2) a1).
  pose proof (cy := TermConv (TermTrans (TermSym y1) y2) a1).
  pose proof (wΓ := boundary_tm_ctx wx).
  destruct (idElimMotiveCtxConv (ctx_refl Γ wΓ) (TypeSym cA)
    (TermConv (TermSym cx) cA)) as [cΓ].
  destruct stability as (_ & sTy & _).
  destruct (sTy _ _ wP' _ cΓ) as [wP''].
  destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
  pose proof (hs := idElim_conv_subst wΓ cx (TermReflCong cA cx)).
  destruct (fst (snd (snd (typing_subst_conv wΓ hs))) _ _ cP) as [cr0].
  pose proof (he := idElim_conv_subst wΓ cy (TermConv ce e1)).
  destruct (fst (snd (snd (typing_subst_conv wΓ he))) _ _ cP) as [cPe].
  constructor; split; try (now eexists); tea.
  split; tea; now eapply wfTermConv, TypeSym.
Qed.

(** The output types of two chained neutral conversions are
    convertible, by uniqueness of types. *)
Lemma neu_red_out_conv {Γ A A' t u v} :
  [Γ |-[al] t ~h u ▹ A] -> [Γ |-[al] u ~h v ▹ A'] ->
  inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ u) ->
  inhabited (well_typed (ta := de) Γ v) -> inhabited ([Γ |-[de] A ≅ A']).
Proof.
  intros d d' wt wu wv.
  destruct (neu_red_sound d wt wu) as [c], (neu_red_sound d' wu wv) as [c'].
  destruct (boundary_tm_conv_r c) as [h], (boundary_tm_conv_l c') as [h'].
  exact (type_uniq h h').
Qed.

Lemma neu_out_conv {Γ A A' t u v} :
  [Γ |-[al] t ~ u ▹ A] -> [Γ |-[al] u ~ v ▹ A'] ->
  inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ u) ->
  inhabited (well_typed (ta := de) Γ v) -> inhabited ([Γ |-[de] A ≅ A']).
Proof.
  intros d d' wt wu wv.
  destruct (neu_sound d wt wu) as [c], (neu_sound d' wu wv) as [c'].
  destruct (boundary_tm_conv_r c) as [h], (boundary_tm_conv_l c') as [h'].
  exact (type_uniq h h').
Qed.

(** Discard a case of an inversion whose neutral is not one. *)
Ltac absurd_neu :=
  solve [inv_whne
    | match goal with
      | h : ConvNeuAlg _ _ _ _ |- _ => solve [inversion h]
      | h : isPosType _ |- _ => solve [inversion h; subst; inv_whne]
      end].
