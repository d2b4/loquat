(** Induction and inversion principles for valid contexts, for the
    systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms, and tactics that instantiate validity
    hypotheses at a valid substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Validity.v at commit 9ca549d, from its section
    Inductions to the end. Moved here from the copies of
    Validity/Induction.v in MLTTSigmaId and MLTTSigmaId_WeakJ, with the
    terms made a parameter, the inversions taking decidable equality of
    the terms for uniqueness of identity proofs on contexts, which the
    rows derive, and wfCtxOfsubstS taking the judgments alone.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, LibLogRel.LogRelUniverse,
    LibLogRel.LogRelDef, LibLogRel.ValidityDef, LibLogRel.AutoSubst,
    Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics TermFormers JudgmentNotations
  NotationsLogRel LogRelPrelude LogRelUniverse LogRelDef ValidityDef.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Equations Require Import Equations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.

Section Inductions.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{WfContext term ta} `{WfType term ta} `{Typing term ta}
    `{ConvType term ta} `{ConvTerm term ta} `{ConvNeuConv term ta}
    `{RedType term ta} `{RedTerm term ta}.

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
    (P : forall {Γ Γ' : list term}, [||-v Γ ≅ Γ'] -> Type)
    (hε : P validEmpty)
    (hsnoc : forall {Γ Γ' A A' l} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A' | VΓ]), P VΓ -> P (validSnoc VΓ VA)) :
    forall {Γ Γ' : list term} (VΓ : [||-v Γ ≅ Γ']), P VΓ.
  Proof.
    intros Γ Γ' [[eq] VΓad]; revert Γ Γ' eq VΓad.
    apply VR_rect.
    - apply hε.
    - intros *; apply hsnoc.
  Defined. (* computes: an eliminator, which reduces on constructors *)

  Import EqNotations.


  (** The inversions below need uniqueness of identity proofs on
      contexts, which decidable equality of the terms gives. *)
  Context {EqDecT : EqDec term}.

  Lemma invValidity {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) :
    match Γ as Γ return forall Γ', [||-v Γ ≅ Γ'] -> Type with
    | nil => fun Γ₀ VΓ₀ => ∑ (e : Γ₀ = nil),
        rew [fun Γ₀ => [||-v nil ≅ Γ₀]] e in VΓ₀ = validEmpty
    | (A :: Γ)%list => fun Γ₀ VΓ₀ =>
      ∑ l A' Γ' (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A' | VΓ]) (e : Γ₀ = (Γ' ,, A')),
        rew [fun Γ₀ => [||-v Γ,,A ≅ Γ₀]] e in VΓ₀ = validSnoc VΓ VA
    end Γ' VΓ.
  Proof.
    pattern Γ, Γ', VΓ; apply validity_rect.
    - exists eq_refl; reflexivity.
    - intros; do 5 eexists; exists eq_refl; reflexivity.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma invValidityEmpty (VΓ : [||-v nil]) : VΓ = validEmpty.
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

Definition wfCtxOfsubstS {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
  `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
  `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
  `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
  `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
  `{ta : tag}
  `{WfContext term ta} `{WfType term ta} `{Typing term ta}
  `{ConvType term ta} `{ConvTerm term ta} `{ConvNeuConv term ta}
  `{RedType term ta} `{RedTerm term ta}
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
