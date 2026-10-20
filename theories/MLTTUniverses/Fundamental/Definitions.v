(** The statements of D3's fundamental lemma: a well-formed context is
    valid, and a well-formed type, a typed term and a conversion are
    valid at some level. Also the tactic that raises the levels of
    valid judgments to a common one.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundCon, FundTy, FundTm,
    FundTyEq, FundTmEq). D3's validity is not indexed by derivations of
    the context and type, so each statement asks only for a level.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.Validity.Validity, .Structural, .Introductions.Universe,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.Validity Require Import Validity Structural.
From Loquat.MLTTUniverses.Validity.Introductions Require Import Universe.

Section Definitions.
  Context `{GenericTypingProperties}.

  Definition FundCon (Γ : context) : Prop := [||-v Γ].

  Definition FundTy (Γ : context) (A : term) : Prop :=
    exists l, [Γ ||-v<l> A].

  Definition FundTyEq (Γ : context) (A B : term) : Prop :=
    exists l, [Γ ||-v<l> A ≅ B].

  Definition FundTm (Γ : context) (A t : term) : Prop :=
    exists l, [Γ ||-v<l> t : A].

  Definition FundTmEq (Γ : context) (A t u : term) : Prop :=
    exists l, [Γ ||-v<l> t ≅ u : A].

  Lemma VTmEq_refl_l {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> t : A].
  Proof. intros h; exact (VTmEq_trans h (VTmEq_sym h)). Qed.

  (** Terms of the decoding of a code of [U j] are valid at level [j]. *)
  Lemma VTmEq_El_level {l l' Γ j a a' x x'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<l'> x ≅ x' : tEl a] ->
    [Γ ||-v<j> x ≅ x' : tEl a].
  Proof.
    intros ha hx; exact (VTmEq_conv (VTyEq_refl_l (VTyEq_El ha)) hx).
  Qed.
End Definitions.

(** Close a valid judgment at a level by one in context at a level
    below it. *)
Ltac fund_up :=
  first
  [ eapply VTyEq_cumu; [|eassumption]; lia
  | eapply VTmEq_cumu; [|eassumption]; lia ].

(** Open the hypotheses of a case of the fundamental lemma. *)
Ltac fund_intros :=
  intros;
  repeat match goal with
  | h : FundTy _ _ |- _ => destruct h
  | h : FundTyEq _ _ _ |- _ => destruct h
  | h : FundTm _ _ _ |- _ => destruct h
  | h : FundTmEq _ _ _ _ |- _ => destruct h
  end.
