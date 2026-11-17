(** Consequences of the stability of the declarative judgments of D2-W
    under substitution: substitution of one and of two terms,
    and the well-formedness of the type of the successor case of the
    recursor and of its conversions.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    sections MoreSubst and ElimSuccHyp.

    The file gives the instances of the classes of LibLogRel's
    SubstProperties at the declarative rules and the substitution
    theorem. typing_subst1 and typing_subst2 are instances of
    LibLogRel's SubstSingle, where their proofs are, generic over the
    terms; the library's other lemmas are used directly.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.LibLogRel Require Import SubstProperties.
From Loquat.LibLogRel Require SubstBasics SubstSingle.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** The library's hypotheses (LibLogRel's SubstProperties) at the
    declarative rules and the substitution theorem. *)
#[export] Instance SubstBaseProperties_de :
  SubstBaseProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ hin; exact (wfVar wfΓ hin).
  - intros * h; inversion h; split; assumption.
  - intros * h; exact (TypeRefl h).
  - intros * h; exact (TermRefl h).
Qed.

#[export] Instance SubstTheoremProperties_de `{!TypingSubst de} :
  SubstTheoremProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_subst wfΔ hσ h).
  - exact (tm_subst wfΔ hσ h).
  - exact (ty_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
  - exact (tm_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
Qed.

#[export] Instance SubstConvProperties_de `{!TypingSubst de} :
  SubstConvProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_conv_subst wfΔ hσ h).
  - exact (tm_conv_subst wfΔ hσ h).
Qed.

Section MoreSubst.

  Context `{!TypingSubst de}.

  Theorem typing_subst1 Γ T :
  (forall (t : term), [Γ |- t : T] ->
    forall (A : term), [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall (t : term), [Γ |- t : T] ->
    forall (A u : term), [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A B : term), [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t'..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t'..] : A[t..]]).
  Proof. exact (SubstSingle.typing_subst1 Γ T). Qed.

  Lemma typing_subst2 {Γ A B} :
    [|- Γ] ->
    (forall P a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ,, A,, B |- P] -> [Γ |- P[b .: a ..]])
    × (forall P P' a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ,, A ,, B |- P ≅ P'] -> [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
  Proof. exact SubstSingle.typing_subst2. Qed.


End MoreSubst.

Section ElimSuccHyp.

  Context `{!TypingSubst de}.

  Lemma elimSuccHypTy_ty Γ P :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ |-[ de ] elimSuccHypTy P].
  Proof.
    intros HΓ HP.
    unfold elimSuccHypTy.
    econstructor.
    1: now econstructor.
    eapply wft_simple_arr.
    1: now eapply HP.
    eapply ty_subst ; eauto.
    1: boundary.
    econstructor.
    - bsimpl.
      eapply well_subst_ext.
      2: eapply SubstBasics.well_subst_up.
      3: eapply SubstBasics.id_subst ; tea.
      2: now econstructor.
      now bsimpl.
    - cbn.
      econstructor.
      eapply typing_meta_conv.
      1: now do 2 econstructor ; tea ; econstructor.
      reflexivity.
  Qed.

  Lemma elimSuccHypTy_conv Γ P P' :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ,, tNat |- P ≅ P' ] ->
    [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
  Proof.
    intros.
    unfold elimSuccHypTy.
    constructor.
    2: constructor.
    1-2: now constructor.
    eapply convty_simple_arr; tea.
    eapply SubstSingle.typing_substmap1; tea.
    do 2 constructor; refine (wfVar _ (in_here _ _)).
    constructor; boundary.
  Qed.

End ElimSuccHyp.
