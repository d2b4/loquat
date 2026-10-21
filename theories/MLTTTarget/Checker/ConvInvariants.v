(** The pre-conditions of the premises of D5's algorithmic conversion
    of types: for each rule, from the well-typedness of
    the conclusion's sides and the earlier premises, the well-typedness
    of the next premise's sides, as [inhabited] facts. D5's soundness
    gives the post-conditions, so they are not restated here.

    Source: Adapted from MLTTSigmaId.Algorithmic.ConvInvariants, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, its section
    Invariants: the lemmas named _prem there, for types. The proofs
    follow the cases of D5's soundness,
    MLTTTarget.Algorithmic.ConvSoundness; the case of decodings is
    written here.

    The file is D3's MLTTUniverses.Checker.ConvInvariants, with the
    case of sums.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvSoundness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries Substitution SubstitutionConv Boundary
  TypeConstructors SubjectReductionSteps Stability ConvCtx TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Types *)

Lemma typeConvRed_prem2 {Γ A A' B B'} :
  [A ⤳* A'] -> [B ⤳* B'] ->
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
  inhabited ([Γ |-[de] A']) /\ inhabited ([Γ |-[de] B']).
Proof.
  intros rA rB [hA] [hB]; split.
  - destruct (subject_reduction_type hA rA) as [cA%RedConvTyC].
    exact (boundary_ty_conv_r cA).
  - destruct (subject_reduction_type hB rB) as [cB%RedConvTyC].
    exact (boundary_ty_conv_r cB).
Qed.

Lemma typePiCongAlg_prem0 {Γ A B A' B'} :
  inhabited ([Γ |-[de] tProd A B]) -> inhabited ([Γ |-[de] tProd A' B']) ->
  inhabited ([Γ |-[de] A]) /\ inhabited ([Γ |-[de] A']).
Proof.
  intros [[hA _]%prod_ty_inv] [[hA' _]%prod_ty_inv]; split; now constructor.
Qed.

Lemma typePiCongAlg_prem1 {Γ A B A' B'} :
  [Γ |-[al] A ≅ A'] ->
  inhabited ([Γ |-[de] tProd A B]) -> inhabited ([Γ |-[de] tProd A' B']) ->
  inhabited ([Γ,, A |-[de] B]) /\ inhabited ([Γ,, A |-[de] B']).
Proof.
  intros d [[hA hB]%prod_ty_inv] [[hA' hB']%prod_ty_inv]; split; [now constructor|].
  destruct (algo_conv_sound_ty _ _ _ hA hA' d) as [cA].
  exact (fst (stability1 _ _ _ cA) _ hB').
Qed.

Lemma typeSigCongAlg_prem0 {Γ A B A' B'} :
  inhabited ([Γ |-[de] tSig A B]) -> inhabited ([Γ |-[de] tSig A' B']) ->
  inhabited ([Γ |-[de] A]) /\ inhabited ([Γ |-[de] A']).
Proof.
  intros [[hA _]%sig_ty_inv] [[hA' _]%sig_ty_inv]; split; now constructor.
Qed.

Lemma typeSigCongAlg_prem1 {Γ A B A' B'} :
  [Γ |-[al] A ≅ A'] ->
  inhabited ([Γ |-[de] tSig A B]) -> inhabited ([Γ |-[de] tSig A' B']) ->
  inhabited ([Γ,, A |-[de] B]) /\ inhabited ([Γ,, A |-[de] B']).
Proof.
  intros d [[hA hB]%sig_ty_inv] [[hA' hB']%sig_ty_inv]; split; [now constructor|].
  destruct (algo_conv_sound_ty _ _ _ hA hA' d) as [cA].
  exact (fst (stability1 _ _ _ cA) _ hB').
Qed.

Lemma typeIdCongAlg_prem0 {Γ A A' x x' y y'} :
  inhabited ([Γ |-[de] tId A x y]) -> inhabited ([Γ |-[de] tId A' x' y']) ->
  inhabited ([Γ |-[de] A]) /\ inhabited ([Γ |-[de] A']).
Proof.
  intros [[hA _ _]%id_ty_inv] [[hA' _ _]%id_ty_inv]; split; now constructor.
Qed.

Lemma typeIdCongAlg_prem1 {Γ A A' x x' y y'} :
  [Γ |-[al] A ≅ A'] ->
  inhabited ([Γ |-[de] tId A x y]) -> inhabited ([Γ |-[de] tId A' x' y']) ->
  inhabited ([Γ |-[de] x : A]) /\ inhabited ([Γ |-[de] x' : A]).
Proof.
  intros d [[hA hx _]%id_ty_inv] [[hA' hx' _]%id_ty_inv]; split; [now constructor|].
  destruct (algo_conv_sound_ty _ _ _ hA hA' d) as [cA].
  constructor; exact (wfTermConv hx' (TypeSym cA)).
Qed.

Lemma typeIdCongAlg_prem2 {Γ A A' x x' y y'} :
  [Γ |-[al] A ≅ A'] ->
  inhabited ([Γ |-[de] tId A x y]) -> inhabited ([Γ |-[de] tId A' x' y']) ->
  inhabited ([Γ |-[de] y : A]) /\ inhabited ([Γ |-[de] y' : A]).
Proof.
  intros d [[hA _ hy]%id_ty_inv] [[hA' _ hy']%id_ty_inv]; split; [now constructor|].
  destruct (algo_conv_sound_ty _ _ _ hA hA' d) as [cA].
  constructor; exact (wfTermConv hy' (TypeSym cA)).
Qed.

Lemma typeSumCongAlg_prem0 {Γ A B A' B'} :
  inhabited ([Γ |-[de] tSum A B]) -> inhabited ([Γ |-[de] tSum A' B']) ->
  inhabited ([Γ |-[de] A]) /\ inhabited ([Γ |-[de] A']).
Proof.
  intros [[hA _]%sum_ty_inv] [[hA' _]%sum_ty_inv]; split; now constructor.
Qed.

Lemma typeSumCongAlg_prem1 {Γ A B A' B'} :
  inhabited ([Γ |-[de] tSum A B]) -> inhabited ([Γ |-[de] tSum A' B']) ->
  inhabited ([Γ |-[de] B]) /\ inhabited ([Γ |-[de] B']).
Proof.
  intros [[_ hB]%sum_ty_inv] [[_ hB']%sum_ty_inv]; split; now constructor.
Qed.

Lemma typeElNeuConvAlg_prem2 {Γ m n} :
  inhabited ([Γ |-[de] tEl m]) -> inhabited ([Γ |-[de] tEl n]) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof.
  intros [[l hm]%el_ty_inv] [[l' hn]%el_ty_inv]; split; constructor; now eexists.
Qed.
