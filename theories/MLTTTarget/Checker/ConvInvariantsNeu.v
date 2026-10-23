(** The pre-conditions of the premises of D5's algorithmic conversion
    of neutrals: for each rule, from the well-typedness of
    the conclusion's sides and the earlier premises, the well-typedness
    of the next premise's sides, as [inhabited] facts. D5's soundness
    gives the post-conditions, so they are not restated here.

    Source: Adapted from MLTTSigmaId.Algorithmic.ConvInvariants and
    MLTTSigmaId.Algorithmic.ConvInvariantsElim, which follow LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), file theories/Algorithmic/Bundled.v at commit
    9ca549d, its section Invariants: the lemmas named _prem there, for
    neutrals. The proofs follow the cases of D5's soundness,
    MLTTTarget.Algorithmic.ConvSoundness; the case of lifts is
    written here.

    The file is D3's MLTTUniverses.Checker.ConvInvariantsNeu, unchanged
    but for its imports; the eliminators of booleans and sums are in
    MLTTTarget.Checker.ConvInvariantsNeuBoolSum.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances, MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments, MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.SubjectReduction,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.NeuElimFacts,
    MLTTTarget.Algorithmic.ConvTransitivityBasics,
    MLTTTarget.TypingProperties.DeclarativeBoundaries.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries Substitution SubstitutionConv Boundary
  TypeConstructors SubjectReduction Stability ConvCtx TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness
  ConvConvBasics NeuElimFacts ConvTransitivityBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Neutrals *)

(** The neutral in head position of an eliminator is well-typed. *)
Ltac head_wt :=
  intros [[T hT]] [[T' hT']];
  destruct (termGen' _ _ _ hT) as [(? & ? & _)];
  destruct (termGen' _ _ _ hT') as [(? & ? & _)];
  cbn [termGenData] in *;
  repeat match goal with
    | h : ∑ _, _ |- _ => destruct h
    | h : _ × _ |- _ => destruct h
    | h : [× _, _ & _] |- _ => destruct h
    | h : [× _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _, _, _ & _] |- _ => destruct h
    end;
  split; constructor; eexists; eassumption.

Lemma neuAppCongAlg_prem0 {Γ m n t u} :
  inhabited (well_typed (ta := de) Γ (tApp m t)) ->
  inhabited (well_typed (ta := de) Γ (tApp n u)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuAppCongAlg_prem1 {Γ m n t u A B} :
  [Γ |-[al] m ~h n ▹ tProd A B] ->
  inhabited (well_typed (ta := de) Γ (tApp m t)) ->
  inhabited (well_typed (ta := de) Γ (tApp n u)) ->
  inhabited ([Γ |-[de] t : A]) /\ inhabited ([Γ |-[de] u : A]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
  destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
  destruct (neu_red_sound d ltac:(constructor; now eexists)
    ltac:(constructor; now eexists)) as [c].
  destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
  destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
  destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
  split; constructor; [exact (wfTermConv ht eA)|exact (wfTermConv hu eA')].
Qed.

Lemma neuNatElimCong_prem0 {Γ n n' P P' hz hz' hs hs'} :
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited (well_typed (ta := de) Γ n) /\ inhabited (well_typed (ta := de) Γ n').
Proof. head_wt. Qed.

Lemma neuNatElimCong_prem1 {Γ n n' P P' hz hz' hs hs'} :
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ,, tNat |-[de] P]) /\ inhabited ([Γ,, tNat |-[de] P']).
Proof.
  intros [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP _ _ _] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' _ _ _] & _)].
  split; now constructor.
Qed.

Lemma neuNatElimCong_prem2 {Γ n n' P P' hz hz' hs hs'} :
  [Γ,, tNat |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ |-[de] hz : P[tZero..]]) /\ inhabited ([Γ |-[de] hz' : P[tZero..]]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wn).
  pose proof (cz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ)))) _ _ cP).
  split; constructor; [exact wz|exact (wfTermConv wz' (TypeSym cz))].
Qed.

Lemma neuNatElimCong_prem3 {Γ n n' P P' hz hz' hs hs'} :
  [Γ,, tNat |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ |-[de] hs : elimSuccHypTy P]) /\
  inhabited ([Γ |-[de] hs' : elimSuccHypTy P]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wn).
  pose proof (cs := elimSuccHypTy_conv _ _ _ wΓ wP cP).
  split; constructor; [exact ws|exact (wfTermConv ws' (TypeSym cs))].
Qed.

Lemma neuEmptyElimCong_prem0 {Γ P P' e e'} :
  inhabited (well_typed (ta := de) Γ (tEmptyElim P e)) ->
  inhabited (well_typed (ta := de) Γ (tEmptyElim P' e')) ->
  inhabited (well_typed (ta := de) Γ e) /\ inhabited (well_typed (ta := de) Γ e').
Proof. head_wt. Qed.

Lemma neuEmptyElimCong_prem1 {Γ P P' e e'} :
  inhabited (well_typed (ta := de) Γ (tEmptyElim P e)) ->
  inhabited (well_typed (ta := de) Γ (tEmptyElim P' e')) ->
  inhabited ([Γ,, tEmpty |-[de] P]) /\ inhabited ([Γ,, tEmpty |-[de] P']).
Proof.
  intros [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP _] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' _] & _)].
  split; now constructor.
Qed.

Lemma neuFstCongAlg_prem0 {Γ m n} :
  inhabited (well_typed (ta := de) Γ (tFst m)) ->
  inhabited (well_typed (ta := de) Γ (tFst n)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuSndCongAlg_prem0 {Γ m n} :
  inhabited (well_typed (ta := de) Γ (tSnd m)) ->
  inhabited (well_typed (ta := de) Γ (tSnd n)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuIdElimCong_prem0 {Γ A A' x x' P P' hr hr' y y' e e'} :
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited (well_typed (ta := de) Γ e) /\ inhabited (well_typed (ta := de) Γ e').
Proof. head_wt. Qed.

Lemma neuIdElimCong_prem1 {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P]) /\
  inhabited ([Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P']).
Proof.
  intros dE w w'.
  destruct (idElim_neu_ctx dE w w') as [[_ _ _ _ _ wP']].
  split; [|now constructor].
  destruct w as [[T hT]]; destruct (termGen' _ _ _ hT) as [(? & [-> _ _ wP _ _ _] & _)].
  now constructor.
Qed.

Lemma neuIdElimCong_prem2 {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([Γ |-[de] hr : P[tRefl A x .: x..]]) /\
  inhabited ([Γ |-[de] hr' : P[tRefl A x .: x..]]).
Proof.
  intros dE dP w w'.
  destruct (idElim_neu_facts dE dP w w') as [[_ _ _ _ _ _ [_ _ _ hr0 _ hr1 _]]].
  split; now constructor.
Qed.

Lemma neuLiftCongAlg_prem0 {Γ n n'} :
  inhabited (well_typed (ta := de) Γ (cLift n)) ->
  inhabited (well_typed (ta := de) Γ (cLift n')) ->
  inhabited (well_typed (ta := de) Γ n) /\ inhabited (well_typed (ta := de) Γ n').
Proof. head_wt. Qed.
