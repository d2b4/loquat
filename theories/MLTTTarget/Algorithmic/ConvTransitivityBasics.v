(** Tools for the transitivity of D5's algorithmic conversion
    (MLTTTarget.Algorithmic.ConvTransitivity): algorithmic
    derivations moved to a convertible context, the convertibility of
    the output types of chained neutral conversions, and a tactic
    discarding the cases of an inversion whose neutral is not one.

    Source: Written here, for MLTTTarget.Algorithmic.ConvTransitivity,
    whose D2 counterpart, adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/Algorithmic/TypedConvPER.v at commit
    9ca549d, reads these facts off D2's bundled invariants. The file is
    D3's MLTTUniverses.Algorithmic.ConvTransitivityBasics, with a term
    conversion moved to a convertible context and retyped there added;
    the facts of the eliminators' neutrals are in
    MLTTTarget.Algorithmic.NeuElimFacts.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvConv,
    MLTTTarget.Algorithmic.ConvSymmetry.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors Stability ConvCtx
  TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness ConvConvBasics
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

(** A term conversion moved to a convertible context and retyped there. *)
Lemma algo_conv_tm_move {Γ Γ' A A' t u} :
  [Γ |-[al] t ≅ u : A] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  inhabited ([Γ' |-[de] A ≅ A']) -> [Γ' |-[al] t ≅ u : A'].
Proof.
  intros d hΓ ht hu c.
  eapply algo_conv_retype; [exact (algo_conv_tm_ctx d hΓ ht hu)|exact c|..].
  - exact (stab_tm hΓ ht).
  - exact (stab_tm hΓ hu).
Qed.

Lemma ctx_cons_conv {Γ A A'} :
  inhabited ([Γ |-[de] A ≅ A']) -> inhabited ([|-[de] Γ,, A ≅ Γ,, A']).
Proof.
  intros [c]; apply conv_ctx_cons_conv; [|now constructor].
  destruct (boundary_ty_conv_l c) as [wA].
  constructor; exact (ctx_refl _ (boundary_ty_ctx wA)).
Qed.

(** ** Facts about neutrals *)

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

(** Discard a case of an inversion whose neutral is not one. *)
Ltac absurd_neu :=
  solve [inv_whne
    | match goal with
      | h : ConvNeuAlg _ _ _ _ |- _ => solve [inversion h]
      | h : isPosType _ |- _ => solve [inversion h; subst; inv_whne]
      end].
