(** Stability of the declarative judgments of D5-Ind under context
    conversion, with the well-formedness of the contexts as premises,
    the signature's declarations scoped: D5's
    (MLTTTarget/TypingProperties/Stability.v), with the telescope
    judgments, whose terms are each stable as a typing is. Also the
    conversion of the last type of a context, and the type of the
    successor case of the recursor.

    Source: Adapted from D5's Stability.v, itself adapted from LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), file theories/TypingProperties/SubstConsequences.v
    at commit 9ca549d, _stability1 and its sections Stability
    (_stability) and ElimSuccHyp, as D5's file's header and ledger row
    record; here they follow from D5-Ind's substitution theorem. As in
    D5, _stability and _stability1 are instances of LibLogRel's
    SubstStability, where their proofs are, generic over the terms; the
    file gives the instances of LibLogRel's
    SubstProperties.SubstTheoremProperties at the substitution theorem
    and of SubstElimSucc.ElimSuccTypingProperties, and restates
    elimSuccHypTy_conv. The telescopes' cases are written here.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily
  WeakDeclarativeInstance Substitution.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

From Loquat.LibLogRel Require Import SubstProperties SubstElimSucc.
From Loquat.LibLogRel Require SubstStability.

(** The substitution theorem, a hypothesis of the library
    (LibLogRel's SubstProperties). *)
#[export] Instance SubstTheoremProperties_de {Σ : Signature} {HΣ : SignatureScoped} :
  SubstTheoremProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (fst (snd typing_subst) _ _ h _ _ wfΔ hσ).
  - exact (fst (snd (snd typing_subst)) _ _ _ h _ _ wfΔ hσ).
  - exact (fst (snd (snd (snd typing_subst))) _ _ _ h _ _ wfΔ hσ).
  - exact (fst (snd (snd (snd (snd typing_subst)))) _ _ _ _ h _ _ wfΔ hσ).
Qed.

(** ** Stability *)

Section Stability.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].
  Let PTele (Γ : context) (pre ts D : list term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> TeleTypingDecl Δ pre ts D.
  Let PTeleConv (Γ : context) (pre ts us D : list term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> TeleConvDecl Δ pre ts us D.

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq PTele PTeleConv.
  Proof.
    red; prod_splitter.
    - intros; exact I.
    - intros * h; exact (SubstStability.stability_ty h).
    - intros * h; exact (SubstStability.stability_tm h).
    - intros * h; exact (SubstStability.stability_tyeq h).
    - intros * h; exact (SubstStability.stability_tmeq h).
    - intros * h; induction h as [|?????? ht _ ih]; intros Δ wfΔ hc; constructor.
      + exact (SubstStability.stability_tm ht _ wfΔ hc).
      + exact (ih _ wfΔ hc).
    - intros * h; induction h as [|???????? ht _ ih]; intros Δ wfΔ hc; constructor.
      + exact (SubstStability.stability_tmeq ht _ wfΔ hc).
      + exact (ih _ wfΔ hc).
  Qed.

End Stability.

Section Stability1.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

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

End Stability1.

(** ** The successor case of the recursor *)

(** The natural numbers' type and the successor of the last variable,
    hypotheses of the library's lemmas on the successor case of the
    recursor (LibLogRel's SubstElimSucc). *)
#[export] Instance ElimSuccTypingProperties_de {Σ : Signature} :
  ElimSuccTypingProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ; now constructor.
  - intros * wfΓ; do 2 econstructor; [exact wfΓ|exact (in_here _ _)].
Qed.

(** The conversion of the type of the successor case, which the audit
    lists; its proof is the library's. *)
Lemma elimSuccHypTy_conv {Σ : Signature} {HΣ : SignatureScoped} Γ P P' :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ,, tNat |- P ≅ P' ] ->
  [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
Proof. exact (SubstElimSucc.elimSuccHypTy_conv Γ P P'). Qed.
