(** Classification of the weak-head normal forms of D2-W at the
    universe, the one type where D2-W uses it: a weak-head normal term
    there is a type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its section WhClassification, as adapted in
    MLTTSigmaId/TypingProperties/WhClassification.v. The lemma
    idElimConv after it is left out: D2-W's algorithmic J compares its
    arguments directly, so no inversion of them is needed. The
    section's lemmas at Π, Σ, ℕ, the empty, identity and neutral types
    (fun_isFun, sig_isPair, nat_isNat, empty_isEmpty, id_isId,
    neutral_isNeutral) and isType_ty, which nothing used, are left out.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import WeakDeclarativeInstance
  PropertiesDefinition ConvCtx Boundary TypeInjectivity.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Classification of weak-head normal forms *)

(** Characterizes the possible weak-head normal forms at a given type. *)

Section WhClassification.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma Uterm_isType Γ A :
    [Γ |-[de] A : U] ->
    whnf A ->
    isType A.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try solve [now econstructor].
    all: exfalso.
    all: eapply termGen' in Hty ; cbn in *.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ U] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: try now cbn in Hconv.
  Qed.

  Lemma type_isType Γ A :
    [Γ |-[de] A] ->
    whnf A ->
    isType A.
  Proof.
    intros [] ; refold; cycle -1.
    1: intros; now eapply Uterm_isType.
    all: econstructor.
  Qed.

End WhClassification.
