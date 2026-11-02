(** Neutral conversion of D5 at the intermediate tag ai has the
    properties that the generic typing interface asks: besides the
    structural ones (MLTTTarget.Algorithmic.IntermediateNeuStructural),
    it is a congruence for variables, the eliminators and lifts. A
    neutral conversion at ai infers a type convertible to its given
    one; the congruences first reduce that type to a weak-head normal
    form and read its head off the conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    ConvNeuAlgProperties, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvNeuInstance. There the instance is at a
    bundled tag whose neutral conversion records its reduced type; here
    the reduction is computed, and the well-typedness of each side is
    read off the declarative congruence rule by boundaries. The lift
    case is written here.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateNeu, with
    the congruences of the eliminators of booleans and sums added.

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
    MLTTTarget.Algorithmic.IntermediateData,
    MLTTTarget.Algorithmic.IntermediateNeuStructural.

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
  ConvSoundness ConvConvBasics ConvSymmetry ConvTransitivity IntermediateData
  IntermediateNeuStructural.

Import DeclarativeTypingData AlgorithmicTypedConvData IntermediateTypingData.

(** ** Congruences *)

Lemma int_neu_var {Γ n A} : inhabited ([Γ |-[de] tRel n : A]) ->
  ConvNeuConvInt Γ A (tRel n) (tRel n).
Proof.
  intros h.
  destruct (in_ctx_dec Γ n) as [[decl hd]|hn].
  - apply (int_neu_build (neuVarConvAlg hd)); uninh; [constructor; now apply TermRefl|].
    exact (type_uniq (wfVar (boundary_tm_ctx h) hd) h).
  - exfalso; uninh; destruct (termGen' _ _ _ h) as [(? & (? & [_ _ hd]) & _)]; eauto.
Qed.

Lemma int_neu_app {Γ f g t u A B} : ConvNeuConvInt Γ (tProd A B) f g ->
  ConvTermInt Γ A t u -> ConvNeuConvInt Γ B[t..] (tApp f t) (tApp g u).
Proof.
  intros h ht; pose proof (c := int_neu_sound h); pose proof (ct := int_tm_sound ht).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  destruct ht as [wt dt].
  apply (int_neu_build (T := T2[t..])).
  - econstructor; [exact d|].
    eapply (algo_conv_retype dt).
    all: uninh; constructor; first [now destruct v | now destruct wt].
  - uninh; constructor; exact (TermAppCong c ct).
  - uninh; destruct v as [_ cB], wt as [ht _]; constructor.
    exact (fst (snd (snd (typing_subst1 _ _ _ ht))) _ _ cB).
Qed.

Lemma int_neu_natElim {Γ P P' hz hz' hs hs' n n'} :
  ConvTypeInt (Γ,, tNat) P P' -> ConvTermInt Γ P[tZero..] hz hz' ->
  ConvTermInt Γ (elimSuccHypTy P) hs hs' -> ConvNeuConvInt Γ tNat n n' ->
  ConvNeuConvInt Γ P[n..] (tNatElim P hz hs n) (tNatElim P' hz' hs' n').
Proof.
  intros hP hz0 hs0 h.
  pose proof (cP := int_ty_sound hP); pose proof (cz := int_tm_sound hz0);
    pose proof (cs := int_tm_sound hs0); pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := P[n..])).
  1: eapply neuNatElimCong; [exact d|exact (int_conv_ty _ _ _ hP)
    |exact (int_conv_tm _ _ _ _ hz0)|exact (int_conv_tm _ _ _ _ hs0)].
  all: uninh; pose proof (c' := TermNatElimCong cP cz cs c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

Lemma int_neu_emptyElim {Γ P P' e e'} :
  ConvTypeInt (Γ,, tEmpty) P P' -> ConvNeuConvInt Γ tEmpty e e' ->
  ConvNeuConvInt Γ P[e..] (tEmptyElim P e) (tEmptyElim P' e').
Proof.
  intros hP h.
  pose proof (cP := int_ty_sound hP); pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := P[e..])).
  1: eapply neuEmptyElimCong; [exact d|exact (int_conv_ty _ _ _ hP)].
  all: uninh; pose proof (c' := TermEmptyElimCong cP c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

Lemma int_neu_fst {Γ A B p p'} : ConvNeuConvInt Γ (tSig A B) p p' ->
  ConvNeuConvInt Γ A (tFst p) (tFst p').
Proof.
  intros h; pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := T1)).
  - eapply neuFstCongAlg; exact d.
  - uninh; constructor; exact (TermFstCong c).
  - uninh; constructor; now destruct v.
Qed.

Lemma int_neu_snd {Γ A B p p'} : ConvNeuConvInt Γ (tSig A B) p p' ->
  ConvNeuConvInt Γ B[(tFst p)..] (tSnd p) (tSnd p').
Proof.
  intros h; pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := T2[(tFst p)..])).
  - eapply neuSndCongAlg; exact d.
  - uninh; constructor; exact (TermSndCong c).
  - uninh; destruct v as [cA cB].
    destruct (boundary_tm_conv_l (TermFstCong c)) as [hf]; constructor.
    exact (fst (snd (snd (typing_subst1 _ _ _ (wfTermConv hf (TypeSym cA))))) _ _ cB).
Qed.

Lemma int_neu_IdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] x : A]) ->
  ConvTypeInt Γ A A' -> ConvTermInt Γ A x x' ->
  ConvTypeInt (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
  ConvTermInt Γ P[tRefl A x .: x..] hr hr' -> ConvTermInt Γ A y y' ->
  ConvNeuConvInt Γ (tId A x y) e e' ->
  ConvNeuConvInt Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
  intros hA hx hAA hxx hP hr0 hy h.
  pose proof (cA := int_ty_sound hAA); pose proof (cx := int_tm_sound hxx);
    pose proof (cP := int_ty_sound hP); pose proof (cr := int_tm_sound hr0);
    pose proof (cy := int_tm_sound hy); pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := P[e .: y..])).
  1: eapply neuIdElimCong; [exact d|exact (int_conv_ty _ _ _ hP)
    |exact (int_conv_tm _ _ _ _ hr0)].
  all: uninh; pose proof (c' := TermIdElim hA hx cA cx cP cr cy c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

Lemma int_neu_boolElim {Γ P P' ht ht' hf hf' b b'} :
  ConvTypeInt (Γ,, tBool) P P' -> ConvTermInt Γ P[tTrue..] ht ht' ->
  ConvTermInt Γ P[tFalse..] hf hf' -> ConvNeuConvInt Γ tBool b b' ->
  ConvNeuConvInt Γ P[b..] (tBoolElim P ht hf b) (tBoolElim P' ht' hf' b').
Proof.
  intros hP ht0 hf0 h.
  pose proof (cP := int_ty_sound hP); pose proof (ct := int_tm_sound ht0);
    pose proof (cf := int_tm_sound hf0); pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := P[b..])).
  1: eapply neuBoolElimCong; [exact d|exact (int_conv_ty _ _ _ hP)
    |exact (int_conv_tm _ _ _ _ ht0)|exact (int_conv_tm _ _ _ _ hf0)].
  all: uninh; pose proof (c' := TermBoolElimCong cP ct cf c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

Lemma int_neu_sumElim {Γ A A' B B' P P' hl hl' hr hr' s s'} :
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
  ConvTypeInt Γ A A' -> ConvTypeInt Γ B B' ->
  ConvTypeInt (Γ ,, tSum A B) P P' ->
  ConvTermInt (Γ ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl hl' ->
  ConvTermInt (Γ ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr hr' ->
  ConvNeuConvInt Γ (tSum A B) s s' ->
  ConvNeuConvInt Γ P[s..] (tSumElim A B P hl hr s) (tSumElim A' B' P' hl' hr' s').
Proof.
  intros hA hB hAA hBB hP hl0 hr0 h.
  pose proof (cA := int_ty_sound hAA); pose proof (cB := int_ty_sound hBB);
    pose proof (cP := int_ty_sound hP); pose proof (cl := int_tm_sound hl0);
    pose proof (cr := int_tm_sound hr0); pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := P[s..])).
  1: eapply neuSumElimCong; [exact d|exact (int_conv_ty _ _ _ hP)
    |exact (int_conv_tm _ _ _ _ hl0)|exact (int_conv_tm _ _ _ _ hr0)].
  all: uninh; pose proof (c' := TermSumElimCong hA hB cA cB cP cl cr c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

Lemma int_neu_lift {Γ l n n'} : ConvNeuConvInt Γ (U l) n n' ->
  ConvNeuConvInt Γ (U (S l)) (cLift n) (cLift n').
Proof.
  intros h; pose proof (c := int_neu_sound h).
  destruct (int_neu_red h) as [T [d cT]].
  hd_view (algo_conv_neu_red_whnf d) cT.
  apply (int_neu_build (T := U (S l))).
  1: eapply neuLiftCongAlg; exact d.
  all: uninh; pose proof (c' := TermcLiftCong c).
  - now constructor.
  - destruct (boundary_tm_conv_ty c') as [w]; constructor; now apply TypeRefl.
Qed.

(** ** Instance *)

Module IntermediateNeuProperties.

  #[export, refine] Instance ConvNeuBaseIntProperties : ConvNeuBaseProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros Γ A; split; [intros ? ?; apply int_neu_sym|intros ? ? ?; apply int_neu_trans].
    - intros *; apply int_neu_conv.
    - intros *; apply int_neu_wk.
    - intros *; apply int_neu_whne.
  Qed.

  #[export, refine] Instance ConvNeuIntProperties : ConvNeuProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros *; apply int_neu_var.
    - intros *; apply int_neu_app.
    - intros *; apply int_neu_natElim.
    - intros *; apply int_neu_emptyElim.
    - intros *; apply int_neu_fst.
    - intros *; apply int_neu_snd.
  Qed.

  #[export, refine] Instance ConvNeuLevelIntProperties : ConvNeuLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai.
    - intros *; apply int_neu_IdElim.
    - intros *; apply int_neu_boolElim.
    - intros *; apply int_neu_sumElim.
    - intros *; apply int_neu_lift.
  Qed.

End IntermediateNeuProperties.
