(** Stability of the declarative judgments of D5 under context
    conversion, with the well-formedness of the contexts as premises:
    D5's boundary lemmas for conversions are [inhabited] statements, so
    the premises stand in for them and the results stay derivations.
    Also the conversion of the last type of a context, and the type of
    the successor case of the recursor. The versions without the premises, as [inhabited]
    statements, are in MLTTTarget.TypingProperties.ConvCtx.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d,
    _stability1 and its sections Stability (_stability) and
    ElimSuccHyp, as adapted for D2 in
    MLTTSigmaId.TypingProperties.SubstConsequences and
    MLTTSigmaId.TypingProperties.Stability; here they follow from D5's
    substitution theorem, by induction on derivations, so they take no
    class of properties as a parameter. _stability and _stability1,
    which the audit lists, are instances of LibLogRel's
    SubstStability, where their proofs are, generic over the terms;
    callers use its other lemmas (reflexivity, symmetry and
    transitivity of context conversion, the variables of convertible
    contexts) directly. The file gives the instance of
    LibLogRel's SubstProperties.SubstTheoremProperties at the
    substitution theorem, and of LibLogRel's
    SubstElimSucc.ElimSuccTypingProperties, where the lemmas of the
    section ElimSuccHyp are, generic over the terms; elimSuccHypTy_conv,
    which the audit lists, is restated here, and callers use the
    library's elimSuccHypTy_ty directly.

    The file is D3's MLTTUniverses.TypingProperties.Stability,
    unchanged but for its imports, which give D5's judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance Substitution.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

From Loquat.LibLogRel Require Import SubstProperties SubstElimSucc.
From Loquat.LibLogRel Require SubstStability.

(** The substitution theorem, a hypothesis of the library
    (LibLogRel's SubstProperties). *)
#[export] Instance SubstTheoremProperties_de :
  SubstTheoremProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (fst (snd typing_subst) _ _ h _ _ wfΔ hσ).
  - exact (fst (snd (snd typing_subst)) _ _ _ h _ _ wfΔ hσ).
  - exact (fst (snd (snd (snd typing_subst))) _ _ _ h _ _ wfΔ hσ).
  - exact (snd (snd (snd (snd typing_subst))) _ _ _ _ h _ _ wfΔ hσ).
Qed.

(** ** Stability *)

Section Stability.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter.
    - intros; exact I.
    - intros * h; exact (SubstStability.stability_ty h).
    - intros * h; exact (SubstStability.stability_tm h).
    - intros * h; exact (SubstStability.stability_tyeq h).
    - intros * h; exact (SubstStability.stability_tmeq h).
  Qed.

End Stability.

(** Changing the last type of a context to a convertible one. *)
Theorem _stability1 (Γ : context) A A' :
  [Γ |- A] ->
  [Γ |- A ≅ A'] ->
  (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
  × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
  × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
  × (forall (T t u : term),
        [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
Proof. exact SubstStability.stability1. Qed.

(** ** The successor case of the recursor *)

(** The natural numbers' type and the successor of the last variable,
    hypotheses of the library's lemmas on the successor case of the
    recursor (LibLogRel's SubstElimSucc). *)
#[export] Instance ElimSuccTypingProperties_de :
  ElimSuccTypingProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ; now constructor.
  - intros * wfΓ; do 2 econstructor; [exact wfΓ|exact (in_here _ _)].
Qed.

(** The conversion of the type of the successor case, which the audit
    lists; its proof is the library's. *)
Lemma elimSuccHypTy_conv Γ P P' :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ,, tNat |- P ≅ P' ] ->
  [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
Proof. exact (SubstElimSucc.elimSuccHypTy_conv Γ P P'). Qed.
