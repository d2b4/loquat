(** The intermediate judgments of D5, under the tag ai: declarative
    typing and reduction, with typed algorithmic conversion between
    declaratively well-typed sides. Their well-typedness is
    [inhabited], since D5's declarative metatheory concludes in
    [inhabited]: so are well-formed contexts, types and terms at ai,
    and a reduction at ai is a declarative one in [inhabited] beside
    the untyped one it performs. Completeness of algorithmic
    conversion is the fundamental lemma at this tag.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, its bundled
    conversion records and the instances of its module
    BundledIntermediateData, as adapted for D2 in
    MLTTSigmaId.Algorithmic.Bundled and
    MLTTSigmaId.Algorithmic.BundledInstances. D2 has a bundled tag and
    an intermediate tag over it; D3 has the intermediate tag only, over
    the algorithmic conversion of tag al.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateData.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Algorithmic conversion between well-typed sides *)

Record ConvTypeInt (Γ : context) (A B : term) : Set := {
  int_conv_ty_wf : inhabited ([Γ |-[de] A] × [Γ |-[de] B]) ;
  int_conv_ty : [Γ |-[al] A ≅ B]
}.

Record ConvTermInt (Γ : context) (A t u : term) : Set := {
  int_conv_tm_wf : inhabited ([Γ |-[de] t : A] × [Γ |-[de] u : A]) ;
  int_conv_tm : [Γ |-[al] t ≅ u : A]
}.

(** Neutral conversion at a type: the algorithm infers a type
    convertible to it. *)
Record ConvNeuConvInt (Γ : context) (A m n : term) : Set := {
  int_conv_ne_wf : inhabited ([Γ |-[de] m : A] × [Γ |-[de] n : A]) ;
  int_conv_ne_ty : term ;
  int_conv_ne : [Γ |-[al] m ~ n ▹ int_conv_ne_ty] ;
  int_conv_ne_conv : inhabited ([Γ |-[de] int_conv_ne_ty ≅ A])
}.

(** ** Reduction with its typing *)

Record RedTypeInt (Γ : context) (A B : term) : Set := {
  int_red_ty_wf : inhabited ([Γ |-[de] A ⤳* B]) ;
  int_red_ty : [A ⤳* B]
}.

Record RedTermInt (Γ : context) (A t u : term) : Set := {
  int_red_tm_wf : inhabited ([Γ |-[de] t ⤳* u : A]) ;
  int_red_tm : [t ⤳* u]
}.

Arguments Build_ConvTypeInt {Γ A B}.
Arguments Build_ConvTermInt {Γ A t u}.
Arguments Build_ConvNeuConvInt {Γ A m n}.
Arguments Build_RedTypeInt {Γ A B}.
Arguments Build_RedTermInt {Γ A t u}.

(** ** Instances *)

Module IntermediateTypingData.

  Definition ai : tag.
  Proof.
    constructor.
  Qed.

  #[export] Instance WfContext_Int : WfContext ai :=
    fun Γ => inhabited (WfContextDecl Γ).
  #[export] Instance WfType_Int : WfType ai :=
    fun Γ A => inhabited (WfTypeDecl Γ A).
  #[export] Instance Typing_Int : Typing ai :=
    fun Γ A t => inhabited (TypingDecl Γ A t).
  #[export] Instance ConvType_Int : ConvType ai := ConvTypeInt.
  #[export] Instance ConvTerm_Int : ConvTerm ai := ConvTermInt.
  #[export] Instance ConvNeuConv_Int : ConvNeuConv ai := ConvNeuConvInt.
  #[export] Instance RedType_Int : RedType ai := RedTypeInt.
  #[export] Instance RedTerm_Int : RedTerm ai := RedTermInt.

  (** Unfold the judgments of ai to the declarative judgments and the
      records above. *)
  Ltac unfold_ai :=
    change (wf_context (ta := ai)) with (fun Γ => inhabited (WfContextDecl Γ)) in *;
    change (wf_type (ta := ai)) with (fun Γ A => inhabited (WfTypeDecl Γ A)) in *;
    change (typing (ta := ai)) with (fun Γ A t => inhabited (TypingDecl Γ A t)) in *;
    cbv beta in *;
    change (conv_type (ta := ai)) with ConvTypeInt in *;
    change (conv_term (ta := ai)) with ConvTermInt in *;
    change (conv_neu_ty (ta := ai)) with ConvNeuConvInt in *;
    change (red_ty (ta := ai)) with RedTypeInt in *;
    change (red_tm (ta := ai)) with RedTermInt in *.

End IntermediateTypingData.

(** ** Examples *)

Import IntermediateTypingData.

Example int_conv_nat : [ε |-[ai] tNat ≅ tNat].
Proof.
  constructor.
  - constructor; split; constructor; constructor.
  - econstructor; [constructor|constructor|constructor].
Qed.
