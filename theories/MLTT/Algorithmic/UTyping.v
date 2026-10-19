(** Algorithmic typing of the MLTT core over untyped conversion: the
    algorithmic judgments, which are parametric in their conversion,
    instantiated with untyped conversion under the tag ual, with an
    example and their soundness for declarative typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit
    9ca549d, whose algorithmic typing in theories/AlgorithmicJudgments.v
    is parametric in its conversion so that it can run over untyped
    conversion, as the typing functions of theories/Checkers/Functions.v
    do with uconv; LogRel-Coq has no tag for it.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances,
    MLTT.UntypedConversion, MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.Algorithmic.TypingSoundness, MLTT.Algorithmic.UConvSoundness.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances UntypedConversion.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTT.Algorithmic Require Import TypingSoundness UConvSoundness.

Import DeclarativeTypingProperties AlgorithmicTypingData.

(** ** Typing over untyped conversion *)

Module UntypedTypingData.

  Definition ual : tag.
  Proof.
    constructor.
  Qed.

  (** Checking compares the inferred type with the given one by untyped
      conversion, which ignores the context. *)
  #[export] Instance ConvType_UAlgo : ConvType ual := fun _ A B => [A ≅ B].

End UntypedTypingData.

Import UntypedTypingData.

(** ** Examples *)

(** The identity on natural numbers checks against its type; the
    inferred codomain is a renaming of [tNat], which the untyped
    conversion compares after computing it. *)
Example ual_check_id : [ε |-[ual] tLambda tNat (tRel 0) ◃ tProd tNat tNat].
Proof.
  econstructor.
  - econstructor ; [constructor|].
    do 2 constructor.
  - cbn.
    econstructor ; [reflexivity|reflexivity|].
    constructor.
    + econstructor ; [reflexivity|reflexivity|constructor].
    + econstructor ; [reflexivity|reflexivity|constructor].
Qed.

(** Zero checks against a type that β-reduces to [tNat]. *)
Example ual_check_beta : [ε |-[ual] tZero ◃ tApp (tLambda U (tRel 0)) tNat].
Proof.
  econstructor.
  - constructor.
  - econstructor ; [reflexivity| |constructor].
    econstructor ; [constructor|reflexivity].
Qed.

(** ** Soundness *)

(** Untyped conversion is sound between well-formed types, which is
    all the generic soundness theorem asks of a conversion. *)
Definition ual_typing_sound :=
  algo_typing_sound_generic (ta := ual) uconv_ty_sound_closed.

Corollary ual_wf_ty_sound_closed Γ A :
  [|-[de] Γ] -> [Γ |-[ual] A] -> [Γ |-[de] A].
Proof.
  intros HΓ HA.
  now eapply ual_typing_sound in HA.
Qed.

Corollary ual_infer_sound_closed Γ A t :
  [|-[de] Γ] -> [Γ |-[ual] t ▹ A] -> [Γ |-[de] t : A].
Proof.
  intros HΓ Ht.
  now eapply ual_typing_sound in Ht.
Qed.

Corollary ual_check_sound_closed Γ A t :
  [Γ |-[de] A] -> [Γ |-[ual] t ◃ A] -> [Γ |-[de] t : A].
Proof.
  intros HA Ht.
  now eapply ual_typing_sound in Ht.
Qed.
