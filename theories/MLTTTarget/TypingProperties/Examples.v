(** Examples of the generic judgments of D5 at the declarative instance,
    well-typed substitutions, context conversion and reduction to
    weak-head normal form, and of stability under weakening, among them
    for pairs, reflexivity, η for pairs, codes, the decoding of a
    lifted variable, the eliminator of sums and η for unit, and under
    substitution, for the eliminator of sums.

    Source: Written here, following the generic interface of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTTarget.GenericTyping.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericTyping,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.Examples, MLTTTarget.ExamplesUniverses,
    MLTTTarget.ExamplesUnitBoolSum,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances Examples ExamplesUniverses ExamplesUnitBoolSum.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance Substitution.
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

(** A code stays a code after weakening, and decoding still forgets the
    lift of a variable. *)
Example ty_code_wk :
  [ ε ,, tEmpty |-[ de ] (cProd (cNat 0) (cNat 0))⟨@wk1 ε tEmpty⟩ : (U 0)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk; [exact ty_code_arr | exact (concons connil (wfTypeEmpty connil))].
Qed.

Example conv_el_lift_wk :
  [ ε ,, U 0 ,, tNat |-[ de ] (tEl (cLift (tRel 0)))⟨@wk1 (ε ,, U 0) tNat⟩
      ≅ (tEl (tRel 0))⟨@wk1 (ε ,, U 0) tNat⟩ ].
Proof.
  apply typing_wk; [exact conv_el_lift|].
  apply concons; [|apply wfTypeNat]; repeat econstructor.
Qed.

(** Case analysis on a sum stays typed after weakening, and η for unit
    stays a conversion. *)
Example ty_sum_elim_wk :
  let Γ := ε ,, tSum tNat tBool in
  [ Γ ,, tEmpty |-[ de ]
      (tSumElim tNat tBool tBool tFalse (tRel 0) (tRel 0))⟨@wk1 Γ tEmpty⟩
      : tBool⟨@wk1 Γ tEmpty⟩ ].
Proof.
  intros Γ.
  assert (HΓ : [ |-[ de ] Γ ]) by exact (concons connil wf_sum).
  apply typing_wk; [exact ty_sum_elim | exact (concons HΓ (wfTypeEmpty HΓ))].
Qed.

Example conv_unit_eta_wk :
  let Γ := ε ,, tUnit in
  [ Γ ,, tEmpty |-[ de ] (tRel 0)⟨@wk1 Γ tEmpty⟩ ≅ tTt⟨@wk1 Γ tEmpty⟩
      : tUnit⟨@wk1 Γ tEmpty⟩ ].
Proof.
  intros Γ.
  assert (HΓ : [ |-[ de ] Γ ]) by exact (concons connil wf_unit).
  apply typing_wk; [exact conv_unit_eta | exact (concons HΓ (wfTypeEmpty HΓ))].
Qed.

(** Case analysis on a sum stays typed when an injection is substituted
    for its variable. *)
Example ty_sum_elim_subst :
  [ ε |-[ de ] (tSumElim tNat tBool tBool tFalse (tRel 0) (tRel 0))[(tInl tNat tBool tZero)..]
      : tBool[(tInl tNat tBool tZero)..] ].
Proof.
  assert (Hl : [ ε |-[ de ] tInl tNat tBool tZero : tSum tNat tBool ])
    by (constructor; now repeat constructor).
  destruct (typing_subst1 _ _ _ Hl) as (_ & htm & _).
  exact (htm _ _ ty_sum_elim).
Qed.
