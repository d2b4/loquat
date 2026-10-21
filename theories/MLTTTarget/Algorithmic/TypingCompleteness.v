(** Completeness of algorithmic typing of D5: every declaratively
    well-formed context and type is algorithmically well-formed, and
    every well-typed term infers a type convertible to its own, so
    checks against it. The conclusions are [inhabited].

    Source: Written here, following the completeness of algorithmic
    typing of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Decidability.v at commit 9ca549d, which takes the
    instances of theories/TypingProperties/LogRelConsequences.v for
    the algorithmic instance, as adapted for D2 in
    MLTTSigmaId.Algorithmic.TypingCompleteness. Upstream takes the
    fundamental lemma at an instance whose typing is algorithmic; here
    the proof is one induction on declarative derivations, with D5's
    completeness of conversion, normalisation and injectivity of type
    constructors.

    The file is D3's MLTTUniverses.Algorithmic.TypingCompleteness, with
    inferences reduced to booleans read as the eliminator of booleans
    asks.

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
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvCompleteness.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries Substitution Boundary SubjectReductionSteps.
From Loquat.MLTTTarget.Algorithmic Require Import ConvConvBasics
  ConvCompleteness.

Import DeclarativeTypingData AlgorithmicTypedConvData AlgorithmicTypingData.

(** ** Inferred types *)

(** A type inferred for a term and convertible to a type in weak-head
    normal form reduces to one, convertible to it. *)
Lemma infer_red {Γ t T H} :
  [Γ |-[al] t ▹ T] -> [Γ |-[de] T ≅ H] ->
  inhabited (∑ H', [Γ |-[al] t ▹h H'] × whnf H' × [Γ |-[de] H' ≅ H]).
Proof.
  intros ht c.
  destruct (boundary_ty_conv_l c) as [hT].
  destruct (ty_whnf_type (inhabits hT)) as [T' [r w]].
  destruct (subject_reduction_type hT r) as [r'].
  constructor; exists T'; repeat split.
  - now econstructor.
  - exact w.
  - eapply TypeTrans; [eapply TypeSym, RedConvTyC; exact r'|exact c].
Qed.

(** A term checks against every type convertible to its inferred one. *)
Lemma infer_check {Γ t T A} :
  [Γ |-[al] t ▹ T] -> [Γ |-[de] T ≅ A] -> inhabited ([Γ |-[al] t ◃ A]).
Proof.
  intros ht c; destruct (algo_conv_ty_complete c) as [c'].
  constructor; now econstructor.
Qed.

(** ** Completeness *)

Definition CTm (Γ : context) (A t : term) : Prop :=
  inhabited (∑ A', [Γ |-[al] t ▹ A'] × [Γ |-[de] A' ≅ A]).

Lemma ctm_check {Γ A t} : CTm Γ A t -> inhabited ([Γ |-[al] t ◃ A]).
Proof. intros [[T [ht c]]]; exact (infer_check ht c). Qed.

Lemma ctm_red {Γ H t} : CTm Γ H t ->
  inhabited (∑ H', [Γ |-[al] t ▹h H'] × whnf H' × [Γ |-[de] H' ≅ H]).
Proof. intros [[T [ht c]]]; exact (infer_red ht c). Qed.

(** A term inferring its own type. *)
Lemma ctm_exact {Γ A t} : [Γ |-[de] t : A] -> [Γ |-[al] t ▹ A] -> CTm Γ A t.
Proof.
  intros h ht; destruct (boundary_tm h) as [hA].
  constructor; exists A; split; [exact ht|now apply TypeRefl].
Qed.

(** Turn the hypothesis [h : CTm Γ H t], where [H] has a head that
    inference reads in weak-head normal form, into such an inference,
    with the head of the inferred type made [H]'s. *)
Ltac ctm_red_hd h :=
  let H' := fresh "H" in let i := fresh "i" in let w := fresh "w" in
  let c := fresh "c" in
  destruct (ctm_red h) as [[H' [i [w c]]]]; clear h;
  hd_view w (inhabits c).

(** Turn every hypothesis [CTm Γ H t] into the premise that algorithmic
    typing asks of [t]: an inference reduced to a universe, natural
    numbers, the empty type or booleans, or a check against [H], except at Π and
    Σ types, whose cases read the parts of the inferred type. *)
Ltac ctm_prem :=
  repeat match goal with
  | h : CTm _ ?H _ |- _ =>
    lazymatch H with
    | tSort _ => ctm_red_hd h
    | tNat => ctm_red_hd h
    | tEmpty => ctm_red_hd h
    | tBool => ctm_red_hd h
    | tProd _ _ => fail
    | tSig _ _ => fail
    | _ => let c := fresh "c" in destruct (ctm_check h) as [c]; clear h
    end
  end; uninh.

Theorem algo_typing_complete_all :
  WfDeclInductionConcl
    (fun Γ => inhabited ([|-[al] Γ]))
    (fun Γ A => inhabited ([Γ |-[al] A]))
    CTm
    (fun _ _ _ => True)
    (fun _ _ _ _ => True).
Proof.
  apply WfDeclInduction.
  (* conversions *)
  all: try (intros; exact I).
  (* contexts and types *)
  all: try (intros; ctm_prem; constructor; now econstructor).
  (* terms that infer their own type *)
  all: try (intros; ctm_prem; eapply ctm_exact; now econstructor).
  - (* λ *)
    intros * hA [hA'] ht [[B' [hi c]]].
    constructor; exists (tProd A B'); split; [now econstructor|].
    eapply TypePiCong; [exact hA|now eapply TypeRefl|exact c].
  - (* application *)
    intros * hf cf ha [[Ta [hia cta]]].
    destruct (ctm_red cf) as [[F [i [w c]]]]; hd_view w (inhabits c); uninh.
    destruct v as [cA cB].
    destruct (infer_check hia (TypeTrans cta cA)) as [ca].
    constructor; eexists; split; [now econstructor|].
    now eapply (typing_subst1 _ _ _ ha).
  - (* first projection *)
    intros * hp cp.
    destruct (ctm_red cp) as [[F [i [w c]]]]; hd_view w (inhabits c); uninh.
    destruct v as [cA cB].
    constructor; eexists; split; [now econstructor|exact cA].
  - (* second projection *)
    intros * hp cp.
    destruct (ctm_red cp) as [[F [i [w c]]]]; hd_view w (inhabits c); uninh.
    destruct v as [cA cB].
    pose proof (wfTermConv (wfTermFst hp) (TypeSym cA)) as hf.
    constructor; eexists; split; [now econstructor|].
    now eapply (typing_subst1 _ _ _ hf).
  - (* conversion *)
    intros * _ [[A' [hi c]]] c' _.
    constructor; exists A'; split; [exact hi|now eapply TypeTrans].
Qed.

(** ** Completeness of algorithmic typing *)

Corollary algo_wf_ctx_complete Γ : [|-[de] Γ] -> inhabited ([|-[al] Γ]).
Proof. destruct algo_typing_complete_all as (h & _); exact (h Γ). Qed.

Corollary algo_wf_ty_complete Γ A : [Γ |-[de] A] -> inhabited ([Γ |-[al] A]).
Proof. destruct algo_typing_complete_all as (_ & h & _); exact (h Γ A). Qed.

Corollary algo_infer_complete Γ A t :
  [Γ |-[de] t : A] ->
  inhabited (∑ A', [Γ |-[al] t ▹ A'] × [Γ |-[de] A' ≅ A]).
Proof. destruct algo_typing_complete_all as (_ & _ & h & _); exact (h Γ A t). Qed.

Corollary algo_check_complete Γ A t :
  [Γ |-[de] t : A] -> inhabited ([Γ |-[al] t ◃ A]).
Proof. intros h; exact (ctm_check (algo_infer_complete Γ A t h)). Qed.

(** For example, the identity on natural numbers infers its type. *)
Example algo_infer_id :
  inhabited (∑ A', [ε |-[al] tLambda tNat (tRel 0) ▹ A'] ×
    [ε |-[de] A' ≅ tProd tNat tNat]).
Proof.
  apply (algo_infer_complete ε (tProd tNat tNat)).
  assert (h : [|-[de] ε,, tNat]) by (constructor; constructor; constructor).
  apply wfTermLam; [econstructor; constructor|].
  eapply wfVar; [exact h|constructor].
Qed.
