(** Decisions that the decision of algorithmic typing of D5 builds
    on: equality of terms, inference of a weak-head normal type, of a
    given one and of a universe, and checking against a well-formed
    type, each from a decision of inference, and tactics that refute
    derivations. Inferred types are unique.

    Source: Adapted from MLTTSigmaId.Checker.TypingDecision, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d: the
    typing functions of theories/Checkers/Functions.v. The inference
    of a universe is written here, for the decodings and codes of D3.

    The file is D3's MLTTUniverses.Checker.CheckDecision, unchanged but
    for its imports.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.Algorithmic.TypingWeakening,
    MLTTTarget.Checker.DecisionBasics,
    MLTTTarget.Checker.TypingDecisionBasics, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import TypingWeakening.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  TypingDecisionBasics.

Import DeclarativeTypingData AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** Decidable equality of terms *)

Definition term_eq_dec (t u : term) : {t = u} + {t <> u}.
Proof.
  decide equality ; first [apply Nat.eq_dec | decide equality].
Defined. (* computes: a decider, run by reduction *)

(** ** Inferred types are unique *)

Lemma infer_det Γ t A A' :
  [Γ |-[al] t ▹ A] -> [Γ |-[al] t ▹ A'] -> A' = A.
Proof. intros H H'; now eapply algo_typing_det in H. Qed.

Lemma infer_red_det Γ t A A' :
  [Γ |-[al] t ▹h A] -> [Γ |-[al] t ▹h A'] -> A' = A.
Proof. intros H H'; now eapply algo_typing_det in H. Qed.

(** ** Inference of a weak-head normal type, and checking *)

(** The result of inference: a type, or a proof that there is none. *)
Definition infer_dec (P : term -> Type) : Type :=
  (∑ A, P A) + (forall A, P A -> False).

Definition infer_red_dec Γ t :
  inhabited ([|-[de] Γ]) -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  infer_dec (fun A => [Γ |-[al] t ▹h A]).
Proof.
  intros wΓ [[A HA]|HA].
  - destruct (ty_whnf (inf_ty wΓ HA)) as [A' rA wA'].
    left ; exists A' ; now econstructor.
  - right ; intros A' H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** Inference of a given weak-head normal type. *)
Definition infer_red_is_dec Γ t T :
  inhabited ([|-[de] Γ]) -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  dec ([Γ |-[al] t ▹h T]).
Proof.
  intros wΓ Ht.
  destruct (infer_red_dec Γ t wΓ Ht) as [[A HA]|HA].
  - destruct (term_eq_dec A T) as [<-|HT].
    + now left.
    + right ; intros H ; apply HT ; now eapply infer_red_det.
  - right ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** Inference of a universe, at the level it gives. *)
Definition infer_univ_dec Γ t :
  inhabited ([|-[de] Γ]) -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  (∑ l, [Γ |-[al] t ▹h U l]) + (forall l, [Γ |-[al] t ▹h U l] -> False).
Proof.
  intros wΓ Ht.
  destruct (infer_red_dec Γ t wΓ Ht) as [[T HT]|HT].
  2: right ; eauto.
  destruct T.
  all: try solve [right ; intros l H ;
    pose proof (infer_red_det _ _ _ _ HT H) ; congruence].
  left ; eexists ; exact HT.
Defined. (* computes: a decider, run by reduction *)

Definition check_dec Γ t A :
  inhabited ([|-[de] Γ]) -> inhabited ([Γ |-[de] A]) ->
  infer_dec (fun A => [Γ |-[al] t ▹ A]) -> dec ([Γ |-[al] t ◃ A]).
Proof.
  intros wΓ hA [[A' HA']|Ht].
  - destruct (conv_ty_dec_inh Γ A' A (inf_ty wΓ HA') hA) as [Hc|Hc].
    + left ; now econstructor.
    + right ; intros H ; inversion H ; subst ; refold.
      apply Hc.
      now erewrite <- (infer_det _ _ _ _ HA' ltac:(eassumption)).
  - right ; intros H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** ** Refutations *)

(** Refutes an algorithmic inference, or well-formedness, of a term
    whose head no rule allows. *)
Ltac no_typing :=
  right ; let H := fresh "H" in
  intros ? H ; inversion H.

Ltac no_wf :=
  right ; let H := fresh "H" in
  intros H ; inversion H.

(** Refutes a derivation whose premise infers a reduced type that the
    decision has shown to be another. *)
Ltac infr_other HT :=
  right ; let H := fresh "H" in
  intros ? H ; inversion H ; subst ;
  match goal with H' : InferRedAlg _ _ _ |- _ =>
    pose proof (infer_red_det _ _ _ _ HT H') ; congruence end.

(** Refutes a code's derivation whose code [a] infers another
    universe than [U l], or whose other premises then fail. *)
Ltac code_other a Ha :=
  right ; let H := fresh "H" in
  intros ? H ; inversion H ; subst ;
  match goal with H' : InferRedAlg _ _ a |- _ =>
    let e := fresh "e" in
    pose proof (infer_red_det _ _ _ _ Ha H') as e ;
    injection e as -> ; eauto end.
