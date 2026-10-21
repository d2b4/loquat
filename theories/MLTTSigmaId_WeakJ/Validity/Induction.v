(** Induction and inversion principles for valid contexts of the MLTT
    core, and tactics that instantiate validity hypotheses at a valid
    substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Validity.v at commit 9ca549d, from its section
    Inductions to the end.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity.
From Equations Require Import Equations.

Set Universe Polymorphism.

Section Inductions.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{Typing ta}
  `{ConvType ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedType ta} `{RedTerm ta}.

  Theorem VR_rect
    (P : forall {Γ Γ' vSubstExt}, VR Γ Γ' vSubstExt -> Type)
    (hε : P VREmpty)
    (hsnoc : forall {Γ Γ' A A' l VΓ VΓad VA},
      P VΓad -> P (VRSnoc (Γ := Γ) (Γ':=Γ') (A := A) (A':=A') (l := l) VΓ VΓad VA)) :
    forall {Γ Γ' vSubstExt} (VΓ : VR Γ Γ' vSubstExt), P VΓ.
  Proof.
    fix ih 4; destruct VΓ; [exact hε | apply hsnoc; apply ih].
  Defined. (* computes: an eliminator, which reduces on constructors *)

  Theorem validity_rect
    (P : forall {Γ Γ' : context}, [||-v Γ ≅ Γ'] -> Type)
    (hε : P validEmpty)
    (hsnoc : forall {Γ Γ' A A' l} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A' | VΓ]), P VΓ -> P (validSnoc VΓ VA)) :
    forall {Γ Γ' : context} (VΓ : [||-v Γ ≅ Γ']), P VΓ.
  Proof.
    intros Γ Γ' [[eq] VΓad]; revert Γ Γ' eq VΓad.
    apply VR_rect.
    - apply hε.
    - intros *; apply hsnoc.
  Defined. (* computes: an eliminator, which reduces on constructors *)

  Import EqNotations.


  (* Example check_uip_context : UIP context. Proof. typeclasses eauto. Qed. *)

  Lemma invValidity {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) :
    match Γ as Γ return forall Γ', [||-v Γ ≅ Γ'] -> Type with
    | nil => fun Γ₀ VΓ₀ => ∑ (e : Γ₀ = ε),
        rew [fun Γ₀ => [||-v ε ≅ Γ₀]] e in VΓ₀ = validEmpty
    | (A :: Γ)%list => fun Γ₀ VΓ₀ =>
      ∑ l A' Γ' (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A' | VΓ]) (e : Γ₀ = (Γ' ,, A')),
        rew [fun Γ₀ => [||-v Γ,,A ≅ Γ₀]] e in VΓ₀ = validSnoc VΓ VA
    end Γ' VΓ.
  Proof.
    pattern Γ, Γ', VΓ; apply validity_rect.
    - exists eq_refl; reflexivity.
    - intros; do 5 eexists; exists eq_refl; reflexivity.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma invValidityEmpty (VΓ : [||-v ε]) : VΓ = validEmpty.
  Proof.
    destruct (invValidity VΓ) as [e h].
    rewrite (uip e eq_refl) in h.
    apply h.
  Qed.

  Lemma invValiditySnoc {Γ Γ' A A'} (VΓ₀ : [||-v Γ ,, A ≅ Γ',, A' ]) :
      ∑ l (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A'| VΓ]), VΓ₀ = validSnoc VΓ VA.
  Proof.
    destruct (invValidity VΓ₀) as (l&?&?&VΓ&VA&e&h).
    depelim e.
    now do 3 eexists.
  Qed.

End Inductions.

(* Unhappy about the naming of inductive hyps with induction Γ, Γ', VΓ using validity_rect *)
(* the tactic indValid VΓ expects an identifier VΓ: [||-v Γ ≅ Γ'] and applies the induction principle *)
Ltac indValid VΓ :=
  match type of VΓ with
  | [||-v ?Γ ≅ ?Γ' ] =>
    pattern Γ, Γ', VΓ; apply validity_rect; clear Γ Γ' VΓ
  end.


(* Tactics to instantiate validity proofs in the context with
  valid substitions *)

Definition wfCtxOfsubstS `{GenericTypingProperties}
  {Γ Γ' Δ σ σ'} {VΓ : [||-v Γ ≅ Γ']} {wfΔ : [|- Δ]} :
  [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ] -> [|- Δ] := fun _ => wfΔ.

Ltac instValid vσ :=
  let wfΔ := (eval unfold wfCtxOfsubstS in (wfCtxOfsubstS vσ)) in
  repeat lazymatch goal with
  | [H : typeValidity _ _ _ _ _ _ |- _] =>
    try (let X := fresh "R" H in pose (X := validTyExt H wfΔ vσ)) ;
     (* TODO: should only do that if vσ : [.. |- σ ≅ σ' : ...] with σ != σ' *)
    try (let X := fresh "Rl" H in pose (X := validTyExt H wfΔ (lrefl vσ))) ;
    try (let X := fresh "Rr" H in pose (X := validTyExt H wfΔ (urefl vσ))) ;
    block H
  | [H : termEqValidity _ _ _ _ _ _ _ _ _ |- _] =>
    try (let X := fresh "R" H in pose (X := validTmExt H wfΔ vσ)) ;
    try (let X := fresh "Rl" H in pose (X := validTmExt H wfΔ (lrefl vσ))) ;
    try (let X := fresh "Rr" H in pose (X := validTmExt H wfΔ (urefl vσ))) ;
    block H
  end; unblock.
