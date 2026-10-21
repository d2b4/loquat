(** Decision of algorithmic typing of D2-W with typed
    algorithmic conversion, in a well-formed context: inference,
    inference of a weak-head normal type, checking against a
    well-formed type, and well-formedness of types, by structural
    recursion on the term.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), at commit 9ca549d: the typing functions of
    theories/Checkers/Functions.v and their termination proof, the
    section TypingTerminates of theories/Checkers/Termination.v, whose
    recursion on the term this file uses to define the decision
    itself, without the partial-function monad. The cases of Σ types,
    pairs, projections, identity types, refl and J are LogRel-Coq's;
    the case of tIdElimComp, which D2-W adds, is written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments, MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.TypingProperties.Normalisation,
    MLTTSigmaId_WeakJ.TypingProperties.NormalisationDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.TypingWeakening,
    MLTTSigmaId_WeakJ.Checker.DecisionBasics,
    MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import PeanoNat.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors Normalisation NormalisationDefinition
  SubstConsequences Stability Boundary.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import TypingSoundness TypingWeakening.
From Loquat.MLTTSigmaId_WeakJ.Checker Require Import DecisionBasics ConvDecisionClosed.

Import DeclarativeTypingProperties AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** Decidable equality of terms and lookup in a context *)

Definition term_eq_dec (t u : term) : {t = u} + {t <> u}.
Proof.
  decide equality ; first [apply Nat.eq_dec | decide equality].
Defined. (* computes: a decider, run by reduction *)

Definition in_ctx_dec Γ n :
  (∑ d, in_ctx Γ n d) + (forall d, in_ctx Γ n d -> False).
Proof.
  induction Γ as [|A Γ IH] in n |- *.
  - right ; intros d H ; inversion H.
  - destruct n as [|n].
    + left ; eexists ; constructor.
    + destruct (IH n) as [[d Hd]|Hn].
      * left ; eexists ; now constructor.
      * right ; intros d H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** ** Inferred types are unique *)

Lemma infer_det Γ t A A' :
  [Γ |-[al] t ▹ A] -> [Γ |-[al] t ▹ A'] -> A' = A.
Proof.
  intros H H'.
  now eapply algo_typing_det in H.
Qed.

Lemma infer_red_det Γ t A A' :
  [Γ |-[al] t ▹h A] -> [Γ |-[al] t ▹h A'] -> A' = A.
Proof.
  intros H H'.
  now eapply algo_typing_det in H.
Qed.

(** ** Inference of a weak-head normal type, and checking *)

(** The result of inference: a type, or a proof that there is none. *)
Definition infer_dec (P : term -> Type) : Type :=
  (∑ A, P A) + (forall A, P A -> False).

Definition infer_red_dec Γ t :
  [|-[de] Γ] -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  infer_dec (fun A => [Γ |-[al] t ▹h A]).
Proof.
  intros HΓ [[A HA]|HA].
  - pose proof HA as HtA%algo_typing_sound ; tea.
    assert [Γ |-[de] A] as HwA by boundary.
    destruct (ty_norm HwA) as [A' HA' wA'].
    left ; exists A' ; now econstructor.
  - right ; intros A' H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** Inference of a given weak-head normal type. *)
Definition infer_red_is_dec Γ t T :
  [|-[de] Γ] -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  dec ([Γ |-[al] t ▹h T]).
Proof.
  intros HΓ Ht.
  destruct (infer_red_dec Γ t HΓ Ht) as [[A HA]|HA].
  - destruct (term_eq_dec A T) as [<-|HT].
    + now left.
    + right ; intros H ; apply HT.
      now eapply infer_red_det.
  - right ; eauto.
Defined. (* computes: a decider, run by reduction *)

Definition check_dec Γ t A :
  [|-[de] Γ] -> [Γ |-[de] A] -> infer_dec (fun A => [Γ |-[al] t ▹ A]) ->
  dec ([Γ |-[al] t ◃ A]).
Proof.
  intros HΓ HA [[A' HA']|Ht].
  - pose proof HA' as HtA'%algo_typing_sound ; tea.
    destruct (algo_conv_ty_dec Γ A' A) as [Hc|Hc] ; [boundary|tea|..].
    + left ; now econstructor.
    + right ; intros H ; inversion H ; subst ; refold.
      apply Hc.
      now erewrite <- (infer_det _ _ _ _ HA' ltac:(eassumption)).
  - right ; intros H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)

(** A term that is not canonical is a type when it infers the
    universe. *)
Definition wf_univ_dec Γ A :
  (isCanonical A -> False) -> [|-[de] Γ] ->
  infer_dec (fun T => [Γ |-[al] A ▹ T]) -> dec ([Γ |-[al] A]).
Proof.
  intros Hcan HΓ HA.
  destruct (infer_red_is_dec Γ A U HΓ HA) as [H|H].
  - left ; now constructor.
  - right ; intros Hw ; inversion Hw ; subst ; eauto.
    all: apply Hcan ; constructor.
Defined. (* computes: a decider, run by reduction *)

(** Refutes an algorithmic typing judgment of a term whose head no
    rule allows. *)
Ltac no_typing :=
  right ; let H := fresh "H" in
  intros ? H ; inversion H.

(** ** The decision, by recursion on the term *)

Definition _typing_dec t : forall Γ, [|-[de] Γ] ->
  infer_dec (fun A => [Γ |-[al] t ▹ A]) × dec ([Γ |-[al] t]).
Proof.
  induction t as [n|s|A IHA B IHB|A IHA t IHt|f IHf a IHa| | |t IHt
    |P IHP hz IHz hs IHs n IHn| |P IHP e IHe|A IHA B IHB|A IHA B IHB a IHa b IHb
    |p IHp|p IHp|A IHA x IHx y IHy|A IHA x IHx|A IHA x IHx P IHP hr IHhr y IHy e IHe
    |A IHA x IHx P IHP hr IHhr] ;
    intros Γ HΓ.
  (* variables *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tRel n ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (in_ctx_dec Γ n) as [[d Hd]|Hn].
    + left ; exists d ; now constructor.
    + right ; intros A H ; inversion H ; subst ; eauto.
  (* the universe *)
  - split ; [no_typing|].
    left ; destruct s ; constructor.
  (* Π *)
  - split.
    + destruct (infer_red_is_dec Γ A U HΓ (fst (IHA Γ HΓ))) as [HAU|HAU].
      2: right ; intros T H ; inversion H ; subst ; eauto.
      assert [|-[de] Γ,, A] as HΓA.
      { eapply algo_typing_sound in HAU ; tea.
        econstructor ; tea ; now econstructor. }
      destruct (infer_red_is_dec (Γ,, A) B U HΓA (fst (IHB _ HΓA))) as [HBU|HBU].
      * left ; exists U ; now constructor.
      * right ; intros T H ; inversion H ; subst ; eauto.
    + destruct (snd (IHA Γ HΓ)) as [HA|HA].
      2: right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
      assert [|-[de] Γ,, A] as HΓA.
      { eapply algo_typing_sound in HA ; tea ; now econstructor. }
      destruct (snd (IHB _ HΓA)) as [HB|HB].
      * left ; now constructor.
      * right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
  (* abstraction *)
  - split.
    2: right ; intros H ; inversion H ; subst ; apply H0 ; constructor.
    destruct (snd (IHA Γ HΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    assert [|-[de] Γ,, A] as HΓA.
    { eapply algo_typing_sound in HA ; tea ; now econstructor. }
    destruct (fst (IHt _ HΓA)) as [[B HB]|HB].
    + left ; exists (tProd A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* application *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tApp f a ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (infer_red_dec Γ f HΓ (fst (IHf Γ HΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T as [| |A B| | | | | | | | | | | | | | | |].
    all: try solve [right ; intros ? H ; inversion H ; subst ;
      match goal with H' : InferRedAlg _ _ _ |- _ =>
        pose proof (infer_red_det _ _ _ _ HT H') ; congruence end].
    eapply algo_typing_sound in HT as HfT ; tea.
    assert [Γ |-[de] tProd A B] as [HwA _]%prod_ty_inv by boundary.
    destruct (check_dec Γ a A HΓ HwA (fst (IHa Γ HΓ))) as [Ha|Ha].
    + left ; exists B[a..] ; now econstructor.
    + right ; intros T H ; inversion H ; subst ; apply Ha.
      match goal with H' : InferRedAlg _ _ _ |- _ =>
        pose proof (infer_red_det _ _ _ _ HT H') as Heq ;
        inversion Heq ; subst ; now eauto end.
  (* natural numbers *)
  - split ; left ; [exists U|] ; now constructor.
  (* zero *)
  - split.
    + left ; exists tNat ; now constructor.
    + right ; intros H ; inversion H ; subst ; apply H0 ; constructor.
  (* successor *)
  - split.
    2: right ; intros H ; inversion H ; subst ; apply H0 ; constructor.
    destruct (infer_red_is_dec Γ t tNat HΓ (fst (IHt Γ HΓ))) as [Ht|Ht].
    + left ; exists tNat ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the recursor *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tNatElim P hz hs n ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (infer_red_is_dec Γ n tNat HΓ (fst (IHn Γ HΓ))) as [Hn|Hn].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    assert [|-[de] Γ,, tNat] as HΓN by (econstructor ; tea ; now econstructor).
    destruct (snd (IHP _ HΓN)) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HP as HP' ; tea.
    destruct (check_dec Γ hz P[tZero..] HΓ) as [Hz|Hz].
    1: eapply typing_subst1 ; tea ; now econstructor.
    1: exact (fst (IHz Γ HΓ)).
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ hs (elimSuccHypTy P) HΓ) as [Hs|Hs].
    1: now eapply elimSuccHypTy_ty.
    1: exact (fst (IHs Γ HΓ)).
    + left ; exists P[n..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the empty type *)
  - split ; left ; [exists U|] ; now constructor.
  (* the eliminator of the empty type *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tEmptyElim P e ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (infer_red_is_dec Γ e tEmpty HΓ (fst (IHe Γ HΓ))) as [He|He].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    assert [|-[de] Γ,, tEmpty] as HΓE by (econstructor ; tea ; now econstructor).
    destruct (snd (IHP _ HΓE)) as [HP|HP].
    + left ; exists P[e..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* Σ *)
  - split.
    + destruct (infer_red_is_dec Γ A U HΓ (fst (IHA Γ HΓ))) as [HAU|HAU].
      2: right ; intros T H ; inversion H ; subst ; eauto.
      assert [|-[de] Γ,, A] as HΓA.
      { eapply algo_typing_sound in HAU ; tea.
        econstructor ; tea ; now econstructor. }
      destruct (infer_red_is_dec (Γ,, A) B U HΓA (fst (IHB _ HΓA))) as [HBU|HBU].
      * left ; exists U ; now constructor.
      * right ; intros T H ; inversion H ; subst ; eauto.
    + destruct (snd (IHA Γ HΓ)) as [HA|HA].
      2: right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
      assert [|-[de] Γ,, A] as HΓA.
      { eapply algo_typing_sound in HA ; tea ; now econstructor. }
      destruct (snd (IHB _ HΓA)) as [HB|HB].
      * left ; now constructor.
      * right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
  (* pairs *)
  - split.
    2: right ; intros H ; inversion H ; subst ; apply H0 ; constructor.
    destruct (snd (IHA Γ HΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HA as HA' ; tea.
    assert [|-[de] Γ,, A] as HΓA by now econstructor.
    destruct (snd (IHB _ HΓA)) as [HB|HB].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HB as HB' ; tea.
    destruct (check_dec Γ a A HΓ HA' (fst (IHa Γ HΓ))) as [Ha|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in Ha as Ha' ; tea.
    destruct (check_dec Γ b B[a..] HΓ) as [Hb|Hb].
    1: now eapply typing_subst1.
    1: exact (fst (IHb Γ HΓ)).
    + left ; exists (tSig A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* first projection *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tFst p ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (infer_red_dec Γ p HΓ (fst (IHp Γ HΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T as [| | | | | | | | | | |A B| | | | | | |].
    all: try solve [right ; intros ? H ; inversion H ; subst ;
      match goal with H' : InferRedAlg _ _ _ |- _ =>
        pose proof (infer_red_det _ _ _ _ HT H') ; congruence end].
    left ; exists A ; now econstructor.
  (* second projection *)
  - enough (Hinf : infer_dec (fun A => [Γ |-[al] tSnd p ▹ A])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (infer_red_dec Γ p HΓ (fst (IHp Γ HΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T as [| | | | | | | | | | |A B| | | | | | |].
    all: try solve [right ; intros ? H ; inversion H ; subst ;
      match goal with H' : InferRedAlg _ _ _ |- _ =>
        pose proof (infer_red_det _ _ _ _ HT H') ; congruence end].
    left ; exists B[(tFst p)..] ; now econstructor.
  (* identity types *)
  - split.
    + destruct (infer_red_is_dec Γ A U HΓ (fst (IHA Γ HΓ))) as [HAU|HAU].
      2: right ; intros T H ; inversion H ; subst ; eauto.
      assert [Γ |-[de] A] as HA.
      { eapply algo_typing_sound in HAU ; tea ; now econstructor. }
      destruct (check_dec Γ x A HΓ HA (fst (IHx Γ HΓ))) as [Hx|Hx].
      2: right ; intros T H ; inversion H ; subst ; eauto.
      destruct (check_dec Γ y A HΓ HA (fst (IHy Γ HΓ))) as [Hy|Hy].
      * left ; exists U ; now constructor.
      * right ; intros T H ; inversion H ; subst ; eauto.
    + destruct (snd (IHA Γ HΓ)) as [HA|HA].
      2: right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
      eapply algo_typing_sound in HA as HA' ; tea.
      destruct (check_dec Γ x A HΓ HA' (fst (IHx Γ HΓ))) as [Hx|Hx].
      2: right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
      destruct (check_dec Γ y A HΓ HA' (fst (IHy Γ HΓ))) as [Hy|Hy].
      * left ; now constructor.
      * right ; intros H ; inversion H ; subst ; eauto ; apply H0 ; constructor.
  (* refl *)
  - split.
    2: right ; intros H ; inversion H ; subst ; apply H0 ; constructor.
    destruct (snd (IHA Γ HΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HA as HA' ; tea.
    destruct (check_dec Γ x A HΓ HA' (fst (IHx Γ HΓ))) as [Hx|Hx].
    + left ; exists (tId A x x) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* J *)
  - enough (Hinf : infer_dec (fun T => [Γ |-[al] tIdElim A x P hr y e ▹ T])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (snd (IHA Γ HΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HA as HA' ; tea.
    destruct (check_dec Γ x A HΓ HA' (fst (IHx Γ HΓ))) as [Hx|Hx].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in Hx as Hx' ; tea.
    pose proof (idElimMotiveCtx HA' Hx') as HΓP.
    destruct (snd (IHP _ HΓP)) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HP as HP' ; tea.
    destruct (check_dec Γ hr P[tRefl A x .: x..] HΓ) as [Hr|Hr].
    1:{ eapply typing_subst2 ; tea.
        cbn ; rewrite 2!wk1_ren_on, 2!shift_one_eq ; now econstructor. }
    1: exact (fst (IHhr Γ HΓ)).
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ y A HΓ HA' (fst (IHy Γ HΓ))) as [Hy|Hy].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in Hy as Hy' ; tea.
    destruct (check_dec Γ e (tId A x y) HΓ) as [He|He].
    1: now econstructor.
    1: exact (fst (IHe Γ HΓ)).
    + left ; exists P[e .: y..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the computation rule of J, as a term *)
  - enough (Hinf : infer_dec (fun T => [Γ |-[al] tIdElimComp A x P hr ▹ T])).
    1: split ; [exact Hinf | apply wf_univ_dec ; tea ; intros H ; inversion H].
    destruct (snd (IHA Γ HΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HA as HA' ; tea.
    destruct (check_dec Γ x A HΓ HA' (fst (IHx Γ HΓ))) as [Hx|Hx].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in Hx as Hx' ; tea.
    pose proof (idElimMotiveCtx HA' Hx') as HΓP.
    destruct (snd (IHP _ HΓP)) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    eapply algo_typing_sound in HP as HP' ; tea.
    destruct (check_dec Γ hr P[tRefl A x .: x..] HΓ) as [Hr|Hr].
    1:{ eapply typing_subst2 ; tea.
        cbn ; rewrite 2!wk1_ren_on, 2!shift_one_eq ; now econstructor. }
    1: exact (fst (IHhr Γ HΓ)).
    + left ; eexists ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)
