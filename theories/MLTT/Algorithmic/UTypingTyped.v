(** Algorithmic typing of the MLTT core over untyped conversion and over
    typed conversion are the same in well-formed contexts: each
    derivation of one gives a derivation of the other, since the two
    conversions agree between well-formed types.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit
    9ca549d: the proofs are inductions over the invariants of
    algorithmic typing, as in its theories/Algorithmic/Bundled.v, with
    the agreement of theories/Algorithmic/UntypedTypedConv.v at the
    checking rule.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.TypingProperties.Boundary, MLTT.Algorithmic.BundledInstances,
    MLTT.Algorithmic.BundledTyping, MLTT.Algorithmic.ConvSoundness,
    MLTT.Algorithmic.UConvSoundness, MLTT.Algorithmic.UConvCompleteness,
    MLTT.Algorithmic.UConvClosed, MLTT.Algorithmic.UTyping.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors Boundary.
From Loquat.MLTT.Algorithmic Require Import BundledInstances BundledTyping
  ConvSoundness UConvSoundness UConvCompleteness UConvClosed UTyping.

Import DeclarativeTypingProperties AlgorithmicTypingData
  AlgorithmicTypedConvData UntypedTypingData.

Set Universe Polymorphism.

(** ** From untyped to typed conversion *)

Section UalToAl.

  Let PTy (Γ : context) (A : term) := [Γ |-[al] A].
  Let PInf (Γ : context) (A t : term) := [Γ |-[al] t ▹ A].
  Let PInfRed (Γ : context) (A t : term) := [Γ |-[al] t ▹h A].
  Let PCheck (Γ : context) (A t : term) := [Γ |-[al] t ◃ A].

  (** Every rule but checking is the same in both; at checking, the
      invariants make both types well-formed. *)
  Theorem ual_al_typing :
    (forall Γ A, [|-[de] Γ] -> [Γ |-[ual] A] -> [Γ |-[al] A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[ual] t ▹ A] -> [Γ |-[al] t ▹ A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[ual] t ▹h A] -> [Γ |-[al] t ▹h A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[de] A] -> [Γ |-[ual] t ◃ A] ->
      [Γ |-[al] t ◃ A]).
  Proof.
    pose proof (algo_typing_discipline (ta := ual) PTy PInf PInfRed PCheck
      uconv_ty_sound_closed) as H.
    subst PTy PInf PInfRed PCheck ; cbn in H.
    edestruct H as (Hty & Hinf & Hred & Hchk).
    all: clear H.
    all: try solve [intros ; prod_hyp_splitter ; now econstructor].
    - intros * _ [Hinf' [Ht _]] Hc HΓ HA'.
      econstructor ; [eassumption|].
      eapply uconv_ty_tconv_closed ; tea.
      now eapply boundary_tm in Ht.
    - repeat split ; intros.
      + now eapply Hty.
      + now eapply Hinf.
      + now eapply Hred.
      + now eapply Hchk.
  Qed.

End UalToAl.

(** ** From typed to untyped conversion *)

Section AlToUal.

  Let PTy (Γ : context) (A : term) := [Γ |-[ual] A].
  Let PInf (Γ : context) (A t : term) := [Γ |-[ual] t ▹ A].
  Let PInfRed (Γ : context) (A t : term) := [Γ |-[ual] t ▹h A].
  Let PCheck (Γ : context) (A t : term) := [Γ |-[ual] t ◃ A].

  Theorem al_ual_typing :
    (forall Γ A, [|-[de] Γ] -> [Γ |-[al] A] -> [Γ |-[ual] A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[al] t ▹ A] -> [Γ |-[ual] t ▹ A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[al] t ▹h A] -> [Γ |-[ual] t ▹h A]) ×
    (forall Γ A t, [|-[de] Γ] -> [Γ |-[de] A] -> [Γ |-[al] t ◃ A] ->
      [Γ |-[ual] t ◃ A]).
  Proof.
    pose proof (algo_typing_discipline (ta := al) PTy PInf PInfRed PCheck
      algo_conv_sound_ty) as H.
    subst PTy PInf PInfRed PCheck ; cbn in H.
    edestruct H as (Hty & Hinf & Hred & Hchk).
    all: clear H.
    all: try solve [intros ; prod_hyp_splitter ; now econstructor].
    - intros * _ [Hinf' [Ht _]] Hc HΓ HA'.
      econstructor ; [eassumption|].
      eapply uconv_ty_complete_closed, algo_conv_sound_ty ; tea.
      now eapply boundary_tm in Ht.
    - repeat split ; intros.
      + now eapply Hty.
      + now eapply Hinf.
      + now eapply Hred.
      + now eapply Hchk.
  Qed.

End AlToUal.
