(** Reducibility of Π types from a reducible domain and codomain, and
    of iterated Π-types piece by piece, for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Pi.v at commit 9ca549d.
    Moved here from the copies of LogicalRelation/Introductions/Pi.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter,
    and the typing of Π types proved by the fields wft_prod and
    convty_prod, where the rows used their gen_typing hints. Written
    here, by LRPiPoly0 at each domain: iterated Π-types reducible piece
    by piece ([ProdsRed], [ProdsRed_red]), for the motive's and the
    branches' types of D5-Ind (docs/plans/d5-families.md, part (i6b1)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Stdlib Require List.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties SigIdGenericConsequences SigIdGenericDerived
  SigIdGenericEta GenericDeterminism LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas LogRelTransitivityLemmasSigId
  LogRelTransitivity LogRelTransitivityConsequences PackedPER
  LogRelInstKripke LogRelIntroPoly.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Loquat.LibLogRel Require Import WhRenLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section PolyRedPi.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {BLaws : BaseFormerLaws (U := U) (Nat := Nat) (Zero := Zero) (Succ := Succ)
      (Empty := Empty)}
    `{!WhRenLaws isType isPosType whnf whne}.

  Lemma LRPiPoly0 {Γ l A A' B B'} (wfΓ : [|- Γ]) (PAB : PolyRed Γ l A A' B B') :
    [Γ ||-Π<l> Prod A B ≅ Prod A' B'].
  Proof.
    eapply mkParamRedTy; tea; intros; [now eapply wft_prod | now eapply convty_prod].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  (** ** Iterated Π-types *)

  (** A substitution under a binder, then the extension of a weakening
      by an argument: the substitution weakened, extended by it. *)
  Lemma subst_up_scons_wk (t a : term) (σ : nat -> term) (ρ : nat -> nat) :
    t[Rel 0 .: σ >> ren1 ↑][a .: ρ >> ids] = t[a .: (fun n => (σ n)⟨ρ⟩)].
  Proof.
    rewrite subst_comp; apply subst_ext; intros [|n]; cbn.
    - now rewrite Rel_subst.
    - unfold funcomp; rewrite ren_as_subst, subst_comp, ren_as_subst.
      apply subst_ext; intros m; unfold funcomp; now rewrite subst_var.
  Qed.

  (** [ProdsRed Γ l D D' B B' σ σ']: the iterated Π-types
      [List.fold_right Prod B D] and [List.fold_right Prod B' D'], at [σ] and
      [σ'], reducible piece by piece, as [PolyRed] has a Π-type's
      pieces: each domain in every weaker context, and the rest at
      every two arguments related there, the substitutions weakened and
      extended by them; the codomains at the end. *)
  Fixpoint ProdsRed (Γ : list term) (l : TypeLevel) (D D' : list term) (B B' : term)
    (σ σ' : nat -> term) : Type :=
    match D, D' with
    | nil, nil => [Γ ||-<l> B[σ] ≅ B'[σ']]
    | cons A D, cons A' D' =>
      ∑ (shp : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> A[σ]⟨ρ⟩ ≅ A'[σ']⟨ρ⟩]),
        forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]), [shp Δ ρ h | Δ ||- a ≅ b : A[σ]⟨ρ⟩] ->
          ProdsRed Δ l D D' B B' (a .: (fun n => (σ n)⟨ρ⟩)) (b .: (fun n => (σ' n)⟨ρ⟩))
    | _, _ => False
    end.

  (** Iterated Π-types reducible piece by piece are reducible. *)
  Lemma ProdsRed_red {l} D : forall {Γ D' B B' σ σ'}, [|- Γ] -> ProdsRed Γ l D D' B B' σ σ' ->
    [Γ ||-<l> (List.fold_right Prod B D)[σ] ≅ (List.fold_right Prod B' D')[σ']].
  Proof.
    induction D as [|A D IH]; intros Γ D' B B' σ σ' wfΓ R;
      destruct D' as [|A' D']; cbn in R; [exact R|destruct R|destruct R|].
    destruct R as (shp & pos).
    cbn [List.fold_right]; rewrite 2!Prod_subst.
    eapply LRPi', LRPiPoly0; [exact wfΓ|].
    unshelve econstructor; [exact shp|].
    intros Δ a b ρ h ha; rewrite 2!subst_up_scons_wk.
    exact (IH _ _ _ _ _ _ h (pos Δ a b ρ h ha)).
  Qed.

  (** No domains: the codomains' reducibility. *)
  Example ProdsRed_nil Γ l B B' σ σ' :
    ProdsRed Γ l nil nil B B' σ σ' = [Γ ||-<l> B[σ] ≅ B'[σ']].
  Proof. reflexivity. Qed.

End PolyRedPi.
