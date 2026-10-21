(** Neutral conversion of D5 at the intermediate tag ai: its relation
    to declarative conversion, the reduction of its inferred type to a
    weak-head normal form, by normalising_type, and its structural
    properties: it is a partial equivalence, stable under conversion
    of its type and weakening, and relates neutrals only. The
    congruences and the instance are in
    MLTTTarget.Algorithmic.IntermediateNeu.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    ConvNeuAlgProperties, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvNeuInstance. There the instance is at a
    bundled tag whose neutral conversion records its reduced type; here
    the reduction is computed, and the well-typedness of each side is
    read off declarative conversion by boundaries.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateNeuStructural,
    with subject reduction's many-step forms read from
    MLTTTarget.TypingProperties.SubjectReductionSteps.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.Algorithmic.ConvProperties,
    MLTTTarget.Algorithmic.ConvWeakening,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvSymmetry,
    MLTTTarget.Algorithmic.ConvTransitivity,
    MLTTTarget.Algorithmic.IntermediateData.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries Substitution Stability Boundary TypeUniqueness
  SubjectReductionSteps ConvCtx.
From Loquat.MLTTTarget.Algorithmic Require Import ConvProperties ConvWeakening
  ConvSoundness ConvConvBasics ConvSymmetry ConvTransitivity IntermediateData.

Import DeclarativeTypingData AlgorithmicTypedConvData IntermediateTypingData.

(** ** From and to the declarative judgments *)

Lemma int_ty_sound {Γ A B} : ConvTypeInt Γ A B -> inhabited ([Γ |-[de] A ≅ B]).
Proof.
  intros [[[hA hB]] d]; exact (algo_conv_sound_ty _ _ _ hA hB d).
Qed.

Lemma int_tm_sound {Γ A t u} :
  ConvTermInt Γ A t u -> inhabited ([Γ |-[de] t ≅ u : A]).
Proof.
  intros [[[ht hu]] d]; exact (algo_conv_sound_tm _ _ _ _ ht hu d).
Qed.

Lemma int_neu_sound {Γ A m n} :
  ConvNeuConvInt Γ A m n -> inhabited ([Γ |-[de] m ≅ n : A]).
Proof.
  intros [w T d [c]].
  destruct w as [[hm hn]].
  destruct (neu_sound d ltac:(constructor; now eexists) ltac:(constructor; now eexists))
    as [c'].
  constructor; exact (TermConv c' c).
Qed.

(** A neutral conversion at ai from an algorithmic one whose type is
    convertible to the given one, and a declarative conversion of its
    sides. *)
Lemma int_neu_build {Γ A T m n} : [Γ |-[al] m ~ n ▹ T] ->
  inhabited ([Γ |-[de] m ≅ n : A]) -> inhabited ([Γ |-[de] T ≅ A]) ->
  ConvNeuConvInt Γ A m n.
Proof.
  intros d c cT; econstructor; [|exact d|exact cT].
  destruct c as [c].
  destruct (boundary_tm_conv_l c) as [hm], (boundary_tm_conv_r c) as [hn].
  constructor; now split.
Qed.

Lemma int_neu_wt {Γ A m n} : ConvNeuConvInt Γ A m n ->
  inhabited (well_typed (ta := de) Γ m) × inhabited (well_typed (ta := de) Γ n).
Proof.
  intros [w _ _ _]; split; destruct w as [[hm hn]]; constructor; now eexists.
Qed.

Lemma int_neu_ctx {Γ A m n} : ConvNeuConvInt Γ A m n -> inhabited ([|-[de] Γ ≅ Γ]).
Proof.
  intros [[[hm _]] _ _ _]; constructor; exact (ctx_refl _ (boundary_tm_ctx hm)).
Qed.

(** The inferred type of a neutral conversion at ai, reduced to a
    weak-head normal form. *)
Lemma int_neu_red {Γ A m n} : ConvNeuConvInt Γ A m n ->
  ∑ T, [Γ |-[al] m ~h n ▹ T] × inhabited ([Γ |-[de] T ≅ A]).
Proof.
  intros [w T d c].
  destruct (ty_whnf_type (Γ := Γ) (A := T)) as [T' [r wT']].
  1: destruct c as [c]; exact (boundary_ty_conv_l c).
  exists T'; split; [econstructor; eassumption|].
  destruct c as [c].
  destruct (boundary_ty_conv_l c) as [wT].
  destruct (subject_reduction_type wT r) as [cT%RedConvTyC].
  constructor; exact (TypeTrans (TypeSym cT) c).
Qed.

(** ** Structural properties *)

Lemma int_neu_sym {Γ A m n} : ConvNeuConvInt Γ A m n -> ConvNeuConvInt Γ A n m.
Proof.
  intros h; pose proof (c := int_neu_sound h); pose proof (int_neu_wt h) as [wm wn].
  pose proof (hΓ := int_neu_ctx h).
  destruct h as [w T d cT].
  destruct (fst (snd (snd algo_conv_sym)) _ _ _ _ d Γ hΓ wm wn) as [T' [d' c']].
  apply (int_neu_build d'); uninh; constructor; [now apply TermSym|now eapply TypeTrans].
Qed.

Lemma int_neu_trans {Γ A m n p} : ConvNeuConvInt Γ A m n ->
  ConvNeuConvInt Γ A n p -> ConvNeuConvInt Γ A m p.
Proof.
  intros h h'; pose proof (c := int_neu_sound h); pose proof (c' := int_neu_sound h').
  pose proof (int_neu_wt h) as [wm wn]; pose proof (int_neu_wt h') as [_ wp].
  destruct h as [w T d cT], h' as [w' T' d' _].
  pose proof (fst (snd (snd algo_conv_trans)) _ _ _ _ d T' p wm wn wp d') as d''.
  apply (int_neu_build d''); [uninh; constructor; now eapply TermTrans|exact cT].
Qed.

Lemma int_neu_conv {Γ A A' m n} : ConvNeuConvInt Γ A m n -> ConvTypeInt Γ A A' ->
  ConvNeuConvInt Γ A' m n.
Proof.
  intros h hA; pose proof (c := int_neu_sound h); pose proof (cA := int_ty_sound hA).
  destruct h as [w T d cT].
  apply (int_neu_build d); uninh; constructor; [now eapply TermConv|now eapply TypeTrans].
Qed.

Lemma int_neu_wk {Γ Δ A m n} (ρ : Δ ≤ Γ) : inhabited ([|-[de] Δ]) ->
  ConvNeuConvInt Γ A m n -> ConvNeuConvInt Δ A⟨ρ⟩ m⟨ρ⟩ n⟨ρ⟩.
Proof.
  intros wΔ h; pose proof (c := int_neu_sound h).
  destruct h as [w T d cT].
  apply (int_neu_build (fst (snd (snd algo_conv_wk)) _ _ _ _ d _ ρ)); uninh; constructor.
  - exact (snd (snd (snd (snd typing_wk))) _ _ _ _ c _ ρ wΔ).
  - exact (fst (snd (snd (snd typing_wk))) _ _ _ cT _ ρ wΔ).
Qed.

Lemma int_neu_whne {Γ A m n} : ConvNeuConvInt Γ A m n -> whne m.
Proof.
  intros [_ T d _]; exact (fst (fst (snd (snd algo_conv_wh)) _ _ _ _ d)).
Qed.
