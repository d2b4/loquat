(** The invariants of the algorithmic conversion rules of D2-W for Σ types
    and identity types: the neutral projections, J and tIdElimComp, and the
    conversion of Σ types, pairs, identity types and refl as terms, as
    in MLTTSigmaId_WeakJ.Algorithmic.ConvInvariants.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, its section
    Invariants from neuFstCongAlg_prem0 to neuSndCongAlg_concl and from
    termSigCongAlg_prem0 to termIdReflCong_concl. J does not reduce,
    so its invariants compare its parameters and last argument by
    conversion, as its neutral conversion does; they and those of
    tIdElimComp are written here. The file is over 250 lines and stays
    whole, as one subject.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity,
    MLTTSigmaId_WeakJ.TypingProperties.SubjectReduction,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConvPER,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition
  SubstConsequences Stability Boundary ConvCtx TypeInjectivity
  SubjectReduction NeutralConv NeutralConvPER DeclarativeInstance.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingProperties.

Set Universe Polymorphism.

(** ** Conversion of projections and J *)

Section SigIdNeutralInvariants.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma neuFstCongAlg_prem0 (Γ : context) (m n : term) :
    well_typed (ta := de) Γ (tFst m) × well_typed (ta := de) Γ (tFst n) ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuFstCongAlg_concl (Γ : context) (m n A B : term) :
    [Γ |-[ de ] m ~ n : tSig A B] ->
    well_typed (ta := de) Γ (tFst m) × well_typed (ta := de) Γ (tFst n) ->
    [Γ |-[ de ] tFst m ~ tFst n : A].
  Proof.
    intros * ? [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuSndCongAlg_prem0 (Γ : context) (m n : term) :
    well_typed (ta := de) Γ (tSnd m) × well_typed (ta := de) Γ (tSnd n) ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuSndCongAlg_concl  (Γ : context) (m n A B : term) :
    [Γ |-[ de ] m ~ n : tSig A B] ->
    well_typed (ta := de) Γ (tSnd m) × well_typed (ta := de) Γ (tSnd n) ->
    [Γ |-[ de ] tSnd m ~ tSnd n : B[(tFst m)..]].
  Proof.
    intros * ? [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuIdElimCong_prem0 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuIdElimCong_prem1 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] x : A] × [Γ |-[ de ] x' : A].
  Proof.
    intros * HA [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    now symmetry.
  Qed.

  Lemma neuIdElimCong_prem2 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P]
    × [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P'].
  Proof.
    intros * HA Hx [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    eapply stability ; tea.
    symmetry.
    eapply idElimMotiveCtxConv ; tea.
    eapply ctx_refl ; boundary.
  Qed.

  Lemma neuIdElimCong_prem3 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] hr : P[tRefl A x .: x..]] × [Γ |-[ de ] hr' : P[tRefl A x .: x..]].
  Proof.
    intros * HA Hx HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    symmetry.
    eapply typing_subst2 ; tea.
    1: boundary.
    cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq; now econstructor.
  Qed.

  Lemma neuIdElimCong_prem4 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] y : A] × [Γ |-[ de ] y' : A].
  Proof.
    intros * HA [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    now symmetry.
  Qed.

  Lemma neuIdElimCong_prem5 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] y ≅ y' : A] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] e : tId A x y] × [Γ |-[ de ] e' : tId A x y].
  Proof.
    intros * HA Hx Hy [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    symmetry.
    now econstructor.
  Qed.

  Lemma neuIdElimCong_concl (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hr ≅ hr' : P[tRefl A x .: x..]] ->
    [Γ |-[ de ] y ≅ y' : A] ->
    [Γ |-[ de ] e ≅ e' : tId A x y] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    intros * HA Hx HP Hr Hy He [[? (?&[->]&?)%termGen'] _].
    now eapply convneu_IdElim.
  Qed.

  Lemma neuIdElimCompCong_prem0 (Γ : context) (A A' x x' P P' hr hr' : term) :
    well_typed (ta := de) Γ (tIdElimComp A x P hr) ×
      well_typed (ta := de) Γ (tIdElimComp A' x' P' hr') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuIdElimCompCong_prem1 (Γ : context) (A A' x x' P P' hr hr' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ (tIdElimComp A x P hr) ×
      well_typed (ta := de) Γ (tIdElimComp A' x' P' hr') ->
    [Γ |-[ de ] x : A] × [Γ |-[ de ] x' : A].
  Proof.
    intros * HA [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    now symmetry.
  Qed.

  Lemma neuIdElimCompCong_prem2 (Γ : context) (A A' x x' P P' hr hr' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    well_typed (ta := de) Γ (tIdElimComp A x P hr) ×
      well_typed (ta := de) Γ (tIdElimComp A' x' P' hr') ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P]
    × [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P'].
  Proof.
    intros * HA Hx [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    eapply stability ; tea.
    symmetry.
    eapply idElimMotiveCtxConv ; tea.
    eapply ctx_refl ; boundary.
  Qed.

  Lemma neuIdElimCompCong_prem3 (Γ : context) (A A' x x' P P' hr hr' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tIdElimComp A x P hr) ×
      well_typed (ta := de) Γ (tIdElimComp A' x' P' hr') ->
    [Γ |-[ de ] hr : P[tRefl A x .: x..]] × [Γ |-[ de ] hr' : P[tRefl A x .: x..]].
  Proof.
    intros * HA Hx HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; [eassumption|].
    econstructor ; tea.
    symmetry.
    eapply typing_subst2 ; tea.
    1: boundary.
    cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq; now econstructor.
  Qed.

  Lemma neuIdElimCompCong_concl (Γ : context) (A A' x x' P P' hr hr' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hr ≅ hr' : P[tRefl A x .: x..]] ->
    well_typed (ta := de) Γ (tIdElimComp A x P hr) ×
      well_typed (ta := de) Γ (tIdElimComp A' x' P' hr') ->
    [Γ |-[ de ] tIdElimComp A x P hr ~ tIdElimComp A' x' P' hr' :
      tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr].
  Proof.
    intros * HA Hx HP Hr [[? (?&[->]&?)%termGen'] _].
    now eapply convneu_IdElimComp.
  Qed.

End SigIdNeutralInvariants.

(** ** Conversion of Σ types, pairs, identity types and refl *)

Section SigIdTermInvariants.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma termSigCongAlg_prem0 (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tSig A B : U] × [Γ |-[ de ] tSig A' B' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    intros * [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    now split.
  Qed.

  Lemma termSigCongAlg_prem1 (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tSig A B : U] × [Γ |-[ de ] tSig A' B' : U] ->
    [Γ,, A |-[ de ] B : U] × [Γ,, A |-[ de ] B' : U].
  Proof.
    intros * ? [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    split.
    1: eassumption.
    eapply stability1 ; tea.
    now constructor.
  Qed.

  Lemma termSigCongAlg_concl (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ,, A |-[ de ] B ≅ B' : U] ->
    [Γ |-[ de ] tSig A B : U] × [Γ |-[ de ] tSig A' B' : U] ->
    [Γ |-[ de ] tSig A B ≅ tSig A' B' : U].
  Proof.
    intros.
    constructor ; tea.
    boundary.
  Qed.

  Lemma termPairConvAlg_prem2 (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] p : tSig A B] × [Γ |-[ de ] q : tSig A B] ->
    [Γ |-[ de ] tFst p : A] × [Γ |-[ de ] tFst q : A].
  Proof.
    intros * ?? [].
    split.
    all: now econstructor.
  Qed.

  Lemma termPairConvAlg_prem3 (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] tFst p ≅ tFst q : A] ->
    [Γ |-[ de ] p : tSig A B] × [Γ |-[ de ] q : tSig A B] ->
    [Γ |-[ de ] tSnd p : B[(tFst p)..]] × [Γ |-[ de ] tSnd q : B[(tFst p)..]].
  Proof.
    intros * ?? ? [Hp ].
    split.
    1: now econstructor.
    econstructor.
    1: now econstructor.
    eapply typing_subst1.
    1: now symmetry.
    constructor.
    now eapply boundary, sig_ty_inv in Hp as [].
  Qed.

  Lemma termPairConvAlg_concl (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] tFst p ≅ tFst q : A] ->
    [Γ |-[ de ] tSnd p ≅ tSnd q : B[(tFst p)..]] ->
    [Γ |-[ de ] p : tSig A B] × [Γ |-[ de ] q : tSig A B] -> [Γ |-[ de ] p ≅ q : tSig A B].
  Proof.
    intros * ?? ? ? [Hp].
    etransitivity; [|now eapply TermPairEta].
    etransitivity; [symmetry; now eapply TermPairEta|].
    eapply boundary, sig_ty_inv in Hp as [].
    econstructor ; tea.
    all: constructor ; boundary.
  Qed.

  Lemma termIdCongAlg_prem0 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    now intros * [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
  Qed.

  Lemma termIdCongAlg_prem1 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] x : A] × [Γ |-[ de ] x' : A].
  Proof.
    intros * ? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    split.
    1: assumption.
    econstructor ; tea.
    now constructor.
  Qed.

  Lemma termIdCongAlg_prem2  (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] y : A] × [Γ |-[ de ] y' : A].
  Proof.
    intros * ?? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    split.
    1: assumption.
    econstructor ; tea.
    now constructor.
  Qed.

  Lemma termIdCongAlg_concl (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] y ≅ y' : A] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] tId A x y ≅ tId A' x' y' : U].
  Proof.
    intros * ??? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    now econstructor.
  Qed.

  Lemma termIdReflCong_concl (Γ : context) (A A' A'' x x' y y' : term) :
    [Γ |-[ de ] tRefl A x : tId A'' y y'] × [Γ |-[ de ] tRefl A' x' : tId A'' y y'] ->
    [Γ |-[ de ] tRefl A x ≅ tRefl A' x' : tId A'' y y'].
  Proof.
    intros * [[?[[-> ??] []%id_ty_inj]]%termGen' [?[[-> ??] []%id_ty_inj]]%termGen'].
    assert [Γ |-[de] A ≅ A'] by
        (etransitivity ; tea ; now symmetry).
    econstructor.
    1: econstructor.
    3: econstructor.
    + eassumption.
    + etransitivity ; tea.
      symmetry.
      now econstructor.
    + now symmetry.
    + eassumption.
    + eassumption.
  Qed.

End SigIdTermInvariants.
