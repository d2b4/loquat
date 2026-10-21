(** The pre-conditions of the premises of D5's algorithmic conversion
    of terms: for each rule, from the typing of the conclusion's sides
    at its type and the earlier premises, the typing of the next
    premise's sides, as [inhabited] facts.

    Source: Adapted from MLTTSigmaId.Algorithmic.ConvInvariantsTerm and
    MLTTSigmaId.Algorithmic.ConvInvariantsSigId, which follow LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), file theories/Algorithmic/Bundled.v at commit
    9ca549d, its section Invariants: the lemmas named _prem there. The
    proofs follow the cases of D5's soundness,
    MLTTTarget.Algorithmic.ConvSoundness; the cases of codes are
    written here.

    The file is D3's MLTTUniverses.Checker.ConvInvariantsTerm, with
    the injections and the code of sums.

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
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.Algorithmic.ConvSoundness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors
  SubjectReductionSteps Stability ConvCtx.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness.

Import DeclarativeTypingData AlgorithmicTypedConvData.

Lemma termConvRed_prem3 {Γ t t' u u' A A'} :
  [A ⤳* A'] -> [t ⤳* t'] -> [u ⤳* u'] ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  inhabited ([Γ |-[de] t' : A']) /\ inhabited ([Γ |-[de] u' : A']).
Proof.
  intros rA rt ru [ht] [hu].
  destruct (boundary_tm ht) as [wA].
  destruct (subject_reduction_type wA rA) as [cA%RedConvTyC].
  destruct (subject_reduction ht rt) as [ct%RedConvTeC].
  destruct (subject_reduction hu ru) as [cu%RedConvTeC].
  destruct (boundary_tm_conv_r ct) as [ht'], (boundary_tm_conv_r cu) as [hu'].
  split; constructor; now eapply wfTermConv.
Qed.

Lemma termSuccCongAlg_prem0 {Γ t t'} :
  inhabited ([Γ |-[de] tSucc t : tNat]) -> inhabited ([Γ |-[de] tSucc t' : tNat]) ->
  inhabited ([Γ |-[de] t : tNat]) /\ inhabited ([Γ |-[de] t' : tNat]).
Proof.
  intros [ht] [ht'].
  destruct (termGen' _ _ _ ht) as [(? & [_ wt] & _)].
  destruct (termGen' _ _ _ ht') as [(? & [_ wt'] & _)].
  split; now constructor.
Qed.

Lemma termFunConvAlg_prem2 {Γ f g A B} :
  inhabited ([Γ |-[de] f : tProd A B]) -> inhabited ([Γ |-[de] g : tProd A B]) ->
  inhabited ([Γ,, A |-[de] eta_expand f : B]) /\
  inhabited ([Γ,, A |-[de] eta_expand g : B]).
Proof.
  intros [hf] [hg]; split; [exact (typing_eta' _ _ _ _ hf)|exact (typing_eta' _ _ _ _ hg)].
Qed.

Lemma termPairConvAlg_prem2 {Γ p q A B} :
  inhabited ([Γ |-[de] p : tSig A B]) -> inhabited ([Γ |-[de] q : tSig A B]) ->
  inhabited ([Γ |-[de] tFst p : A]) /\ inhabited ([Γ |-[de] tFst q : A]).
Proof. intros [hp] [hq]; split; constructor; now eapply wfTermFst. Qed.

Lemma termPairConvAlg_prem3 {Γ p q A B} :
  [Γ |-[al] tFst p ≅ tFst q : A] ->
  inhabited ([Γ |-[de] p : tSig A B]) -> inhabited ([Γ |-[de] q : tSig A B]) ->
  inhabited ([Γ |-[de] tSnd p : B[(tFst p)..]]) /\
  inhabited ([Γ |-[de] tSnd q : B[(tFst p)..]]).
Proof.
  intros d [hp] [hq].
  destruct (boundary_tm hp) as [[wA wB]%sig_ty_inv].
  destruct (algo_conv_sound_tm _ _ _ _ (wfTermFst hp) (wfTermFst hq) d) as [c1].
  destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c1)) _ wB) as [cB].
  split; constructor; [exact (wfTermSnd hp)|exact (wfTermConv (wfTermSnd hq) cB)].
Qed.

(** The premises of a code at a universe, with the level read off the
    universe. *)
Ltac code_inv :=
  let h := fresh "h" in let h' := fresh "h'" in
  intros h h'; destruct h as [h], h' as [h'];
  let e := fresh "e" in let e' := fresh "e'" in
  destruct (termGen' _ _ _ h) as [(? & (? & [-> ? ? ?]) & e)]
  || destruct (termGen' _ _ _ h) as [(? & (? & [-> ? ?]) & e)];
  destruct (termGen' _ _ _ h') as [(? & (? & [-> ? ? ?]) & e')]
  || destruct (termGen' _ _ _ h') as [(? & (? & [-> ? ?]) & e')];
  apply univ_ty_inj in e, e'; subst.

Lemma termcProdCongAlg_prem0 {Γ l a a' b b'} :
  inhabited ([Γ |-[de] cProd a b : U l]) -> inhabited ([Γ |-[de] cProd a' b' : U l]) ->
  inhabited ([Γ |-[de] a : U l]) /\ inhabited ([Γ |-[de] a' : U l]).
Proof. code_inv; split; now constructor. Qed.

Lemma termcProdCongAlg_prem1 {Γ l a a' b b'} :
  [Γ |-[al] a ≅ a' : U l] ->
  inhabited ([Γ |-[de] cProd a b : U l]) -> inhabited ([Γ |-[de] cProd a' b' : U l]) ->
  inhabited ([Γ,, tEl a |-[de] b : U l]) /\ inhabited ([Γ,, tEl a |-[de] b' : U l]).
Proof.
  intros d; code_inv; split; [now constructor|].
  match goal with wa : [Γ |-[de] a : U _], wa' : [Γ |-[de] a' : U _],
    wb' : [Γ,, tEl a' |-[de] b' : U _] |- _ =>
    destruct (algo_conv_sound_tm _ _ _ _ wa wa' d) as [ca];
    exact (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') end.
Qed.

Lemma termcSigCongAlg_prem0 {Γ l a a' b b'} :
  inhabited ([Γ |-[de] cSig a b : U l]) -> inhabited ([Γ |-[de] cSig a' b' : U l]) ->
  inhabited ([Γ |-[de] a : U l]) /\ inhabited ([Γ |-[de] a' : U l]).
Proof. code_inv; split; now constructor. Qed.

Lemma termcSigCongAlg_prem1 {Γ l a a' b b'} :
  [Γ |-[al] a ≅ a' : U l] ->
  inhabited ([Γ |-[de] cSig a b : U l]) -> inhabited ([Γ |-[de] cSig a' b' : U l]) ->
  inhabited ([Γ,, tEl a |-[de] b : U l]) /\ inhabited ([Γ,, tEl a |-[de] b' : U l]).
Proof.
  intros d; code_inv; split; [now constructor|].
  match goal with wa : [Γ |-[de] a : U _], wa' : [Γ |-[de] a' : U _],
    wb' : [Γ,, tEl a' |-[de] b' : U _] |- _ =>
    destruct (algo_conv_sound_tm _ _ _ _ wa wa' d) as [ca];
    exact (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') end.
Qed.

Lemma termcIdCongAlg_prem0 {Γ l a a' x x' y y'} :
  inhabited ([Γ |-[de] cId a x y : U l]) -> inhabited ([Γ |-[de] cId a' x' y' : U l]) ->
  inhabited ([Γ |-[de] a : U l]) /\ inhabited ([Γ |-[de] a' : U l]).
Proof. code_inv; split; now constructor. Qed.

Lemma termcIdCongAlg_prem1 {Γ l a a' x x' y y'} :
  [Γ |-[al] a ≅ a' : U l] ->
  inhabited ([Γ |-[de] cId a x y : U l]) -> inhabited ([Γ |-[de] cId a' x' y' : U l]) ->
  inhabited ([Γ |-[de] x : tEl a]) /\ inhabited ([Γ |-[de] x' : tEl a]).
Proof.
  intros d; code_inv; split; [now constructor|].
  match goal with wa : [Γ |-[de] a : U _], wa' : [Γ |-[de] a' : U _],
    wx' : [Γ |-[de] x' : tEl a'] |- _ =>
    destruct (algo_conv_sound_tm _ _ _ _ wa wa' d) as [ca];
    constructor; exact (wfTermConv wx' (TypeSym (TypeElCong ca))) end.
Qed.

Lemma termcIdCongAlg_prem2 {Γ l a a' x x' y y'} :
  [Γ |-[al] a ≅ a' : U l] ->
  inhabited ([Γ |-[de] cId a x y : U l]) -> inhabited ([Γ |-[de] cId a' x' y' : U l]) ->
  inhabited ([Γ |-[de] y : tEl a]) /\ inhabited ([Γ |-[de] y' : tEl a]).
Proof.
  intros d; code_inv; split; [now constructor|].
  match goal with wa : [Γ |-[de] a : U _], wa' : [Γ |-[de] a' : U _],
    wy' : [Γ |-[de] y' : tEl a'] |- _ =>
    destruct (algo_conv_sound_tm _ _ _ _ wa wa' d) as [ca];
    constructor; exact (wfTermConv wy' (TypeSym (TypeElCong ca))) end.
Qed.

Lemma termInlCongAlg_prem0 {Γ A A' A'' B B' B'' a a'} :
  inhabited ([Γ |-[de] tInl A B a : tSum A'' B'']) ->
  inhabited ([Γ |-[de] tInl A' B' a' : tSum A'' B'']) ->
  inhabited ([Γ |-[de] a : A'']) /\ inhabited ([Γ |-[de] a' : A'']).
Proof.
  intros [h] [h'].
  destruct (termGen' _ _ _ h) as [(? & [-> _ _ wa] & [[cA _]]%sum_ty_inj)].
  destruct (termGen' _ _ _ h') as [(? & [-> _ _ wa'] & [[cA' _]]%sum_ty_inj)].
  split; constructor; [exact (wfTermConv wa cA)|exact (wfTermConv wa' cA')].
Qed.

Lemma termInrCongAlg_prem0 {Γ A A' A'' B B' B'' b b'} :
  inhabited ([Γ |-[de] tInr A B b : tSum A'' B'']) ->
  inhabited ([Γ |-[de] tInr A' B' b' : tSum A'' B'']) ->
  inhabited ([Γ |-[de] b : B'']) /\ inhabited ([Γ |-[de] b' : B'']).
Proof.
  intros [h] [h'].
  destruct (termGen' _ _ _ h) as [(? & [-> _ _ wb] & [[_ cB]]%sum_ty_inj)].
  destruct (termGen' _ _ _ h') as [(? & [-> _ _ wb'] & [[_ cB']]%sum_ty_inj)].
  split; constructor; [exact (wfTermConv wb cB)|exact (wfTermConv wb' cB')].
Qed.

Lemma termcSumCongAlg_prem0 {Γ l a a' b b'} :
  inhabited ([Γ |-[de] cSum a b : U l]) -> inhabited ([Γ |-[de] cSum a' b' : U l]) ->
  inhabited ([Γ |-[de] a : U l]) /\ inhabited ([Γ |-[de] a' : U l]).
Proof. code_inv; split; now constructor. Qed.

Lemma termcSumCongAlg_prem1 {Γ l a a' b b'} :
  inhabited ([Γ |-[de] cSum a b : U l]) -> inhabited ([Γ |-[de] cSum a' b' : U l]) ->
  inhabited ([Γ |-[de] b : U l]) /\ inhabited ([Γ |-[de] b' : U l]).
Proof. code_inv; split; now constructor. Qed.

Lemma termNeuConvAlg_prem0 {Γ m n P} :
  inhabited ([Γ |-[de] m : P]) -> inhabited ([Γ |-[de] n : P]) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. intros [hm] [hn]; split; constructor; now eexists. Qed.
