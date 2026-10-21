(** The pre-conditions of the premises of D5's algorithmic conversion
    of the neutral eliminators of booleans and sums: for each rule,
    from the well-typedness of the conclusion's sides and the earlier
    premises, the well-typedness of the next premise's sides, as
    [inhabited] facts, as MLTTTarget.Checker.ConvInvariantsNeu states
    them for the other neutrals.

    Source: Written here, in the form of D3's
    MLTTUniverses.Checker.ConvInvariantsNeu, which follows LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), file theories/Algorithmic/Bundled.v at commit
    9ca549d, its section Invariants: the eliminator of booleans as that
    of the natural numbers, the eliminator of sums as J, through
    MLTTTarget.Algorithmic.NeuElimFacts.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.NeuElimFacts,
    MLTTTarget.Checker.ConvInvariantsNeu.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries Substitution Boundary ConvCtx.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness
  NeuElimFacts.
From Loquat.MLTTTarget.Checker Require Import ConvInvariantsNeu.

Import DeclarativeTypingData AlgorithmicTypedConvData.

Lemma neuBoolElimCong_prem0 {Γ P P' ht ht' hf hf' b b'} :
  inhabited (well_typed (ta := de) Γ (tBoolElim P ht hf b)) ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P' ht' hf' b')) ->
  inhabited (well_typed (ta := de) Γ b) /\ inhabited (well_typed (ta := de) Γ b').
Proof. head_wt. Qed.

Lemma neuBoolElimCong_prem1 {Γ P P' ht ht' hf hf' b b'} :
  inhabited (well_typed (ta := de) Γ (tBoolElim P ht hf b)) ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P' ht' hf' b')) ->
  inhabited ([Γ,, tBool |-[de] P]) /\ inhabited ([Γ,, tBool |-[de] P']).
Proof.
  intros [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP _ _ _] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' _ _ _] & _)].
  split; now constructor.
Qed.

Lemma neuBoolElimCong_prem2 {Γ P P' ht ht' hf hf' b b'} :
  [Γ,, tBool |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P ht hf b)) ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P' ht' hf' b')) ->
  inhabited ([Γ |-[de] ht : P[tTrue..]]) /\ inhabited ([Γ |-[de] ht' : P[tTrue..]]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wt wf wb] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wt' wf' wb'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wb).
  pose proof (ct := fst (snd (snd (typing_subst1 _ _ _ (wfTermTrue wΓ)))) _ _ cP).
  split; constructor; [exact wt|exact (wfTermConv wt' (TypeSym ct))].
Qed.

Lemma neuBoolElimCong_prem3 {Γ P P' ht ht' hf hf' b b'} :
  [Γ,, tBool |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P ht hf b)) ->
  inhabited (well_typed (ta := de) Γ (tBoolElim P' ht' hf' b')) ->
  inhabited ([Γ |-[de] hf : P[tFalse..]]) /\ inhabited ([Γ |-[de] hf' : P[tFalse..]]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wt wf wb] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wt' wf' wb'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wb).
  pose proof (cf := fst (snd (snd (typing_subst1 _ _ _ (wfTermFalse wΓ)))) _ _ cP).
  split; constructor; [exact wf|exact (wfTermConv wf' (TypeSym cf))].
Qed.

Lemma neuSumElimCong_prem0 {Γ A A' B B' P P' hl hl' hr hr' s s'} :
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited (well_typed (ta := de) Γ s) /\ inhabited (well_typed (ta := de) Γ s').
Proof. head_wt. Qed.

Lemma neuSumElimCong_prem1 {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([Γ,, tSum A B |-[de] P]) /\ inhabited ([Γ,, tSum A B |-[de] P']).
Proof.
  intros ds w w'.
  destruct (sumElim_neu_ctx ds w w') as [[_ _ _ wP']].
  split; [|now constructor].
  destruct w as [[T hT]]; destruct (termGen' _ _ _ hT) as [(? & [-> _ _ wP _ _ _] & _)].
  now constructor.
Qed.

Lemma neuSumElimCong_prem2 {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  [Γ,, tSum A B |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([Γ,, A |-[de] hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]) /\
  inhabited ([Γ,, A |-[de] hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]).
Proof.
  intros ds dP w w'.
  destruct (sumElim_neu_facts ds dP w w') as [[_ _ _ _ _ _ _ [_ hl0 hl1 _ _ _ _]]].
  split; now constructor.
Qed.

Lemma neuSumElimCong_prem3 {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  [Γ,, tSum A B |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([Γ,, B |-[de] hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]) /\
  inhabited ([Γ,, B |-[de] hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]).
Proof.
  intros ds dP w w'.
  destruct (sumElim_neu_facts ds dP w w') as [[_ _ _ _ _ _ _ [_ _ _ _ hr0 hr1 _]]].
  split; now constructor.
Qed.
