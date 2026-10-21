(** Uniqueness of types for D5: any two types of a term are convertible.
    D5's universes are cumulative by lifts, not by subsumption, so a
    code has the universe of its level only. D5's injectivity is an
    [inhabited] statement, so this is too.

    Source: Written here, following the generation lemma and the
    injectivity of type constructors of LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d, as adapted for D5 in
    MLTTTarget.DeclarativeInduction and
    MLTTTarget.TypingProperties.TypeConstructors.

    The file is D3's MLTTUniverses.TypingProperties.TypeUniqueness,
    with the case of the code of sums.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.ConvCtx.

    License: MIT; written here. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import Substitution
  Boundary TypeConstructors ConvCtx.

Import DeclarativeTypingData.

(** Two types given by generation are convertible. *)
Theorem type_uniq {Γ t A B} :
  [Γ |- t : A] -> [Γ |- t : B] -> inhabited ([Γ |- A ≅ B]).
Proof.
  induction t in Γ, A, B |- *; intros hA hB.
  all: destruct (termGen' _ _ _ hA) as [(A1 & gd1 & eA)].
  all: destruct (termGen' _ _ _ hB) as [(A2 & gd2 & eB)].
  all: cbn in gd1, gd2; try solve [destruct gd1].
  all: enough (h : inhabited ([Γ |- A1 ≅ A2]))
    by (destruct h as [h]; constructor;
        exact (TypeTrans (TypeSym eA) (TypeTrans h eB))).
  all: destruct (boundary_ty_conv_l eA) as [wA1].
  all: repeat match goal with H : ∑ _, _ |- _ => destruct H end.
  all: prod_hyp_splitter; subst.
  (** Generation gives the same type in all but ten cases. *)
  all: try solve [constructor; now apply TypeRefl].
  - destruct (in_ctx_inj _ _ _ _ i0 i); constructor; now apply TypeRefl.
  - destruct (IHt2 _ _ _ t0 t) as [c]; constructor.
    eapply TypePiCong; [exact w0|now apply TypeRefl|exact c].
  - destruct (IHt1 _ _ _ t3 t) as [c].
    destruct (prod_ty_inj c) as [[cA cB]].
    constructor; eapply typing_subst1; [exact t0|exact cB].
  - destruct (IHt _ _ _ t1 t0) as [c].
    destruct (sig_ty_inj c) as [[cA cB]].
    now constructor.
  - destruct (IHt _ _ _ t1 t0) as [c].
    destruct (sig_ty_inj c) as [[cA cB]].
    constructor; eapply typing_subst1; [exact (wfTermFst t1)|exact cB].
  (** A code's level is that of the universe of its first argument. *)
  - destruct (IHt1 _ _ _ t3 t) as [c%univ_ty_inj]; subst.
    constructor; now apply TypeRefl.
  - destruct (IHt1 _ _ _ t3 t) as [c%univ_ty_inj]; subst.
    constructor; now apply TypeRefl.
  - destruct (IHt1 _ _ _ t5 t) as [c%univ_ty_inj]; subst.
    constructor; now apply TypeRefl.
  - destruct (IHt1 _ _ _ t3 t) as [c%univ_ty_inj]; subst.
    constructor; now apply TypeRefl.
  - destruct (IHt _ _ _ t1 t0) as [c%univ_ty_inj]; subst.
    constructor; now apply TypeRefl.
Qed.
