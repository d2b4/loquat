(** Tools for D5's algorithmic derivations built from [inhabited]
    declarative facts: decidable types whose inhabitation gives an
    element, the decision of [in_ctx], the head of a type in weak-head
    normal form read off a conversion, the weak-head normal form of a
    well-formed type in [Type], and declarative facts carried across
    convertible contexts. D5's declarative metatheory concludes in
    [inhabited], and these turn it into the data that a [Type]-valued
    algorithmic derivation needs.

    Source: Written here, for the stability of D5's algorithmic
    conversion (MLTTTarget.Algorithmic.ConvConv), whose D2
    counterpart, adapted from LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvProperties.v at commit 9ca549d, uses
    [Type]-valued declarative facts directly.

    The file is D3's MLTTUniverses.Algorithmic.ConvConvBasics, with the
    positive types of booleans and sums.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.NormalisationDefinition,
    MLTTTarget.TypingProperties.Normalisation,
    MLTTTarget.TypingProperties.NormalisationType,
    MLTTTarget.Algorithmic.ConvSoundness.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  Boundary TypeConstructors ConvCtx NormalisationDefinition Normalisation
  NormalisationType.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Type-valued data from inhabited facts *)

(** A decidable type is inhabited only if it has an element. *)
Lemma inhabited_dec {P : Type} : P + (P -> False) -> inhabited P -> P.
Proof. intros [p|np] h; [exact p|exfalso; destruct h; auto]. Qed.

Lemma in_ctx_dec (Γ : context) n :
  (∑ d, in_ctx Γ n d) + (forall d, in_ctx Γ n d -> False).
Proof.
  induction Γ as [|A Γ IH] in n |- *.
  - right; intros d h; inversion h.
  - destruct n as [|n].
    + left; eexists; constructor.
    + destruct (IH n) as [[d h]|h].
      * left; eexists; now constructor.
      * right; intros d h'; inversion h'; subst; eauto.
Qed.

Lemma algo_conv_neu_red_whnf {Γ T m n} : [Γ |-[al] m ~h n ▹ T] -> whnf T.
Proof. now destruct 1. Qed.

Lemma ty_conv_hd {Γ T T'} :
  whnf T -> whnf T' -> inhabited ([Γ |-[de] T ≅ T']) ->
  type_hd_view (ta := de) Γ T T'.
Proof. intros w w' [h]; exact (ty_conv_inj w w' h). Qed.

(** Read the head of a type in weak-head normal form off its conversion
    to a type whose head is known, discarding the other heads. *)
Ltac hd_view w c :=
  let v := fresh "v" in
  lazymatch type of c with inhabited ([_ |-[de] ?T ≅ ?T']) =>
    first [is_var T;
      pose proof (ty_conv_hd w (ltac:(constructor) : whnf T') c) as v;
      destruct T; cbn in v; try contradiction;
      try (lazymatch type of v with ?x = _ => subst x end)
    | pose proof (ty_conv_hd (ltac:(constructor) : whnf T) w c) as v;
      destruct T'; cbn in v; try contradiction;
      try (lazymatch type of v with _ = ?y => subst y end)]
  end.

(** The weak-head normal form of a type known to be well-formed. *)
Lemma ty_whnf_type {Γ A} :
  inhabited ([Γ |-[de] A]) -> ∑ A', [A ⤳* A'] × whnf A'.
Proof.
  intros h.
  assert (n : inhabited (normalising A)) by (destruct h; now eapply ty_norm).
  destruct (normalising_type A n) as [A' r w].
  now exists A'.
Qed.

Lemma isPosType_conv {Γ P P'} :
  isPosType P -> whnf P' -> inhabited ([Γ |-[de] P ≅ P']) -> isPosType P'.
Proof.
  intros hP w c.
  assert (wP : whnf P) by (destruct hP; now constructor).
  pose proof (ty_conv_hd wP w c) as v.
  destruct hP as [| | | | | |P ne]; [..|destruct ne]; destruct P'; cbn in v.
  all: try contradiction; try now constructor.
  inversion w; now constructor.
Qed.

(** ** Declarative facts across convertible contexts *)

(** In a goal in [Prop], take every inhabited hypothesis apart. *)
Ltac uninh :=
  repeat match goal with h : inhabited _ |- _ => destruct h as [h] end.

Section Across.

  Context {Γ' Γ : context} (hΓ : inhabited ([|-[de] Γ' ≅ Γ])).

  Lemma stab_ty {A} : inhabited ([Γ |-[de] A]) -> inhabited ([Γ' |-[de] A]).
  Proof.
    intros h; pose proof hΓ as [c]; uninh; destruct stability as (_ & s & _).
    exact (s _ _ h _ c).
  Qed.

  Lemma stab_tm {A t} :
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ' |-[de] t : A]).
  Proof.
    intros h; pose proof hΓ as [c]; uninh; destruct stability as (_ & _ & s & _).
    exact (s _ _ _ h _ c).
  Qed.

  Lemma stab_ty_conv {A B} :
    inhabited ([Γ |-[de] A ≅ B]) -> inhabited ([Γ' |-[de] A ≅ B]).
  Proof.
    intros h; pose proof hΓ as [c]; uninh; destruct stability as (_ & _ & _ & s & _).
    exact (s _ _ _ h _ c).
  Qed.

  Lemma stab_tm_conv {A t u} :
    inhabited ([Γ |-[de] t ≅ u : A]) -> inhabited ([Γ' |-[de] t ≅ u : A]).
  Proof.
    intros h; pose proof hΓ as [c]; uninh; destruct stability as (_ & _ & _ & _ & s).
    exact (s _ _ _ _ h _ c).
  Qed.

  Lemma stab_wt {t} :
    inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ' t).
  Proof.
    intros [[T h]]; destruct (stab_tm (inhabits h)) as [h'].
    constructor; now eexists.
  Qed.

  Lemma stab_refl {A} : inhabited ([Γ |-[de] A]) -> inhabited ([Γ' |-[de] A ≅ A]).
  Proof. intros h; destruct (stab_ty h) as [h']; constructor; now apply TypeRefl. Qed.

  Lemma conv_ctx_cons {A} :
    inhabited ([Γ |-[de] A]) -> inhabited ([|-[de] Γ',, A ≅ Γ,, A]).
  Proof.
    intros h; destruct (stab_refl h) as [c]; destruct hΓ as [hΓ'].
    constructor; now constructor.
  Qed.

End Across.

Lemma neu_sound {Γ A m n} : [Γ |-[al] m ~ n ▹ A] ->
  inhabited (well_typed (ta := de) Γ m) -> inhabited (well_typed (ta := de) Γ n) ->
  inhabited ([Γ |-[de] m ≅ n : A]).
Proof.
  intros d [wm] [wn]; exact (fst (snd (snd algo_conv_sound)) _ _ _ _ d wm wn).
Qed.

Lemma neu_red_sound {Γ A m n} : [Γ |-[al] m ~h n ▹ A] ->
  inhabited (well_typed (ta := de) Γ m) -> inhabited (well_typed (ta := de) Γ n) ->
  inhabited ([Γ |-[de] m ≅ n : A]).
Proof.
  intros d [wm] [wn]; exact (fst (snd (snd (snd algo_conv_sound))) _ _ _ _ d wm wn).
Qed.

Lemma neu_ty {Γ A m n} : [Γ |-[al] m ~ n ▹ A] ->
  inhabited (well_typed (ta := de) Γ m) -> inhabited (well_typed (ta := de) Γ n) ->
  inhabited ([Γ |-[de] A]).
Proof.
  intros d wm wn; destruct (neu_sound d wm wn) as [c].
  exact (boundary_tm_conv_ty c).
Qed.
