(** Facts the decision of algorithmic typing of D3 uses: what the
    soundness of algorithmic typing gives about the contexts and types
    of the subproblems, as [inhabited] declarative judgments, and the
    weak-head normal form of a type and conversion between types,
    computed from such judgments.

    Source: Written here, for MLTTUniverses.Checker.TypingDecision,
    after the premises that the typing functions of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024, theories/Checkers/Functions.v at commit 9ca549d)
    establish before each recursive call, as D2's
    MLTTSigmaId.Checker.TypingDecision states them inline. The steps
    for J are those of MLTTUniverses.Algorithmic.TypingSoundness.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.DeclarativeInduction,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.TypingProperties.NormalisationDefinition,
    MLTTUniverses.TypingProperties.Substitution,
    MLTTUniverses.TypingProperties.SubstitutionConv,
    MLTTUniverses.TypingProperties.Boundary,
    MLTTUniverses.TypingProperties.Stability,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.TypingSoundness,
    MLTTUniverses.Algorithmic.DeepNormalisation,
    MLTTUniverses.Checker.DeepNormType,
    MLTTUniverses.Checker.DecisionBasics,
    MLTTUniverses.Checker.ConvDecision.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  NormalisationDefinition Substitution SubstitutionConv Boundary Stability
  ConvCtx.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvSoundness
  TypingSoundness DeepNormalisation.
From Loquat.MLTTUniverses.Checker Require Import DeepNormType
  DecisionBasics ConvDecision.

Import DeclarativeTypingData AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** Soundness, from an [inhabited] well-formed context *)

Lemma wf_sound {Γ A} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> inhabited ([Γ |-[de] A]).
Proof. intros [w] h; exact (fst algo_typing_sound _ _ h w). Qed.

Lemma inf_sound {Γ A t} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] t ▹ A] -> inhabited ([Γ |-[de] t : A]).
Proof. intros [w] h; exact (fst (snd algo_typing_sound) _ _ _ h w). Qed.

Lemma infr_sound {Γ A t} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] t ▹h A] -> inhabited ([Γ |-[de] t : A]).
Proof. intros [w] h; exact (fst (snd (snd algo_typing_sound)) _ _ _ h w). Qed.

Lemma check_sound {Γ A t} :
  inhabited ([Γ |-[de] A]) -> [Γ |-[al] t ◃ A] -> inhabited ([Γ |-[de] t : A]).
Proof. intros [w] h; exact (snd (snd (snd algo_typing_sound)) _ _ _ h w). Qed.

Lemma inf_ty {Γ A t} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] t ▹ A] -> inhabited ([Γ |-[de] A]).
Proof. intros w h; destruct (inf_sound w h) as [h']; exact (boundary_tm h'). Qed.

Lemma infr_ty {Γ A t} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] t ▹h A] -> inhabited ([Γ |-[de] A]).
Proof. intros w h; destruct (infr_sound w h) as [h']; exact (boundary_tm h'). Qed.

(** ** Contexts and types of the subproblems *)

Lemma ctx_ext {Γ A} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> inhabited ([|-[de] Γ,, A]).
Proof.
  intros w h; destruct w as [w'], (wf_sound (inhabits w') h) as [hA].
  constructor; now constructor.
Qed.

Lemma el_ty {Γ a l} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] a ▹h U l] -> inhabited ([Γ |-[de] tEl a]).
Proof.
  intros w h; destruct (infr_sound w h) as [ha]; constructor; now econstructor.
Qed.

Lemma ctx_ext_el {Γ a l} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] a ▹h U l] -> inhabited ([|-[de] Γ,, tEl a]).
Proof.
  intros w h; destruct w as [w'], (el_ty (inhabits w') h) as [hA].
  constructor; now constructor.
Qed.

Lemma app_dom {Γ f A B} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] f ▹h tProd A B] -> inhabited ([Γ |-[de] A]).
Proof.
  intros w h; destruct (infr_ty w h) as [hP].
  destruct (prod_ty_inv _ _ _ hP) as [hA _]; now constructor.
Qed.

Lemma natElim_zero {Γ P} :
  inhabited ([|-[de] Γ]) -> [Γ,, tNat |-[al] P] -> inhabited ([Γ |-[de] P[tZero..]]).
Proof.
  intros w h; destruct w as [w'].
  assert (hN : [Γ |-[de] tNat]) by now econstructor.
  destruct (wf_sound (inhabits (concons w' hN)) h) as [hP].
  constructor; exact (fst (typing_subst1 _ _ _ (wfTermZero w')) _ hP).
Qed.

Lemma natElim_succ {Γ P} :
  inhabited ([|-[de] Γ]) -> [Γ,, tNat |-[al] P] ->
  inhabited ([Γ |-[de] elimSuccHypTy P]).
Proof.
  intros w h; destruct w as [w'].
  assert (hN : [Γ |-[de] tNat]) by now econstructor.
  destruct (wf_sound (inhabits (concons w' hN)) h) as [hP].
  constructor; exact (elimSuccHypTy_ty _ _ w' hP).
Qed.

Lemma pair_snd {Γ A B a} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> [Γ,, A |-[al] B] ->
  [Γ |-[al] a ◃ A] -> inhabited ([Γ |-[de] B[a..]]).
Proof.
  intros w hA hB ha; destruct (wf_sound w hA) as [hA'].
  destruct (wf_sound (ctx_ext w hA) hB) as [hB'].
  destruct (check_sound (inhabits hA') ha) as [ha'].
  constructor; exact (fst (typing_subst1 _ _ _ ha') _ hB').
Qed.

Lemma id_ty {Γ A x y} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> [Γ |-[al] x ◃ A] ->
  [Γ |-[al] y ◃ A] -> inhabited ([Γ |-[de] tId A x y]).
Proof.
  intros w hA hx hy; destruct (wf_sound w hA) as [hA'].
  destruct (check_sound (inhabits hA') hx) as [hx'].
  destruct (check_sound (inhabits hA') hy) as [hy'].
  constructor; now constructor.
Qed.

Lemma idElim_ctx {Γ A x} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> [Γ |-[al] x ◃ A] ->
  inhabited ([|-[de] Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)]).
Proof.
  intros w hA hx; destruct w as [w'], (wf_sound (inhabits w') hA) as [hA'].
  destruct (check_sound (inhabits hA') hx) as [hx'].
  destruct (idElimMotiveCtxConv (ctx_refl Γ w') (TypeRefl hA') (TermRefl hx'))
    as [cΓ].
  destruct (conv_ctx_wf cΓ) as [[wΓ' _]]; now constructor.
Qed.

Lemma idElim_refl {Γ A x P} :
  inhabited ([|-[de] Γ]) -> [Γ |-[al] A] -> [Γ |-[al] x ◃ A] ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P] ->
  inhabited ([Γ |-[de] P[tRefl A x .: x..]]).
Proof.
  intros w hA hx hP; destruct (wf_sound (idElim_ctx w hA hx) hP) as [hP'].
  destruct w as [w'], (wf_sound (inhabits w') hA) as [hA'].
  destruct (check_sound (inhabits hA') hx) as [hx'].
  pose proof (hs := idElim_conv_subst w' (TermRefl hx')
    (TermRefl (wfTermRefl hA' hx'))).
  destruct (fst (typing_subst_conv w' hs) _ hP') as [cPr].
  exact (boundary_ty_conv_l cPr).
Qed.

(** ** Normal forms and conversion of types, in [Type] *)

(** The weak-head normal form of a well-formed type. *)
Definition ty_whnf {Γ A} : inhabited ([Γ |-[de] A]) -> normalising A :=
  ty_norm_inh.

(** Algorithmic conversion of two well-formed types is decidable. *)
Definition conv_ty_dec_inh Γ A B :
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
  dec ([Γ |-[al] A ≅ B]).
Proof.
  intros hA hB.
  refine (fst (snd (snd (snd (snd _conv_dec)))) _ _ _ B hA hB).
  apply dnorm_ty_type; destruct hA as [hA']; exact (dnorm_ty_complete hA').
Defined. (* computes: a decider, run by reduction *)
