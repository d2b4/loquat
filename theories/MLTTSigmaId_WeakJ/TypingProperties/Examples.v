(** Examples of the generic judgments of D2-W at the declarative instance,
    well-typed substitutions, context conversion and reduction to
    weak-head normal form, and of stability under weakening, among them
    for pairs, reflexivity, η for pairs and the computation term of J.

    Source: Written here, following the generic interface of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTSigmaId_WeakJ.GenericTyping.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericTyping,
    MLTTSigmaId_WeakJ.DeclarativeTyping, MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.Examples,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances Examples.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance.
Import DeclarativeTypingData.

(** Substituting zero for the one variable of [ε ,, ℕ] is a well-typed
    substitution from the empty context. *)
Example subst_zero : [ ε |-[ de ]s tZero .. : ε ,, tNat ].
Proof.
  apply well_scons.
  - apply well_sempty.
  - exact (wfTermZero connil).
Qed.

Example ctx_conv : [ |-[ de ] ε ,, tNat ≅ ε ,, tNat ].
Proof.
  apply conv_ccons; [apply conv_cempty | exact (TypeRefl (wfTypeNat connil))].
Qed.

(** [ℕ] is already a weak-head normal type. *)
Example nat_whnf : [ ε |-[ de ] tNat ↘ ].
Proof.
  exists tNat.
  - split; [exact (wfTypeNat connil)|].
    split; [exact (wfTypeNat connil) | apply redIdAlg
      | exact (TypeRefl (wfTypeNat connil))].
  - constructor.
Qed.

(** The identity function stays typed after weakening by a variable of
    the empty type. *)
Example ty_id_nat_wk :
  [ ε ,, tEmpty |-[ de ] (tLambda tNat (tRel 0))⟨@wk1 ε tEmpty⟩
      : (arr tNat tNat)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk; [exact ty_id_nat | exact (concons connil (wfTypeEmpty connil))].
Qed.

(** A pair and a proof by reflexivity stay typed after weakening, and η
    for pairs stays a conversion. *)
Example ty_pair_wk :
  [ ε ,, tEmpty |-[ de ] (tPair tNat tNat tZero tZero)⟨@wk1 ε tEmpty⟩
      : (tSig tNat tNat)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk; [exact ty_pair | exact (concons connil (wfTypeEmpty connil))].
Qed.

Example ty_refl_wk :
  [ ε ,, tEmpty |-[ de ] (tRefl tNat tZero)⟨@wk1 ε tEmpty⟩
      : (tId tNat tZero tZero)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk; [exact ty_refl | exact (concons connil (wfTypeEmpty connil))].
Qed.

Example conv_pair_eta_wk :
  let Γ := ε ,, tSig tNat tNat in
  [ Γ ,, tEmpty |-[ de ]
      (tPair tNat tNat (tFst (tRel 0)) (tSnd (tRel 0)))⟨@wk1 Γ tEmpty⟩
      ≅ (tRel 0)⟨@wk1 Γ tEmpty⟩ : (tSig tNat tNat)⟨@wk1 Γ tEmpty⟩ ].
Proof.
  intros Γ.
  assert (HΓ : [ |-[ de ] Γ ]) by exact (concons connil wf_sig).
  apply typing_wk; [exact conv_pair_eta | exact (concons HΓ (wfTypeEmpty HΓ))].
Qed.

(** The computation term of J stays typed after weakening, and so does
    its congruence. *)
Example ty_idelim_comp_wk :
  [ ε ,, tEmpty |-[ de ] (tIdElimComp tNat tZero tNat tZero)⟨@wk1 ε tEmpty⟩
      : (tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero))
          tZero)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk;
    [exact ty_idelim_comp | exact (concons connil (wfTypeEmpty connil))].
Qed.

Example conv_idelim_comp_wk :
  [ ε ,, tEmpty |-[ de ] (tIdElimComp tNat tZero tNat tZero)⟨@wk1 ε tEmpty⟩
      ≅ (tIdElimComp tNat tZero tNat tZero)⟨@wk1 ε tEmpty⟩
      : (tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero))
          tZero)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk;
    [exact conv_idelim_comp | exact (concons connil (wfTypeEmpty connil))].
Qed.
