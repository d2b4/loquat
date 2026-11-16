(** Stability of typing under substitution, for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms: a
    well-typed substitution preserves well-formedness, typing and
    conversion, and convertible substitutions give convertible results
    (typing_subst_ty, typing_subst_tm, typing_subst_ty_conv,
    typing_subst_tm_conv). Each follows from the fundamental lemma at
    the instance whose judgments it concerns, which with the inversion
    of a context extension is a hypothesis, through
    FundamentalSubst.v.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Subst, the four cases of _typing_subst. Moved here from
    the copies of TypingProperties/Substitution.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, each case its
    own lemma, and the well-formedness of the substitution's domain,
    which the rows found by their boundary lemmas, a premise, the last.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericProperties GenericJudgments TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  GenericDeterminism LogRelWhRedTy LogRelInversion WhRenLaws
  ValidityIrrelevance ValidityInduction LogRelEscape FundamentalDef
  FundamentalSubst.
From Loquat.LibLogRel Require Utils.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws SigIdLaws BaseFormerLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

Section FundamentalSubstTyping.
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
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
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
    `{!WhRenLaws isType isPosType whnf whne}
    {subst_fun : (nat -> term) -> term -> term}
    {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

  (** The fundamental lemma at the judgments of [ta], and the inversion
      of a context extension. *)
  Variable fundTy : forall Γ A, [Γ |-[ta] A] -> FundTy (ta := ta) Γ A.
  Variable fundTm : forall Γ A t, [Γ |-[ta] t : A] -> FundTm (ta := ta) Γ A t.
  Variable fundTyEq : forall Γ A B, [Γ |-[ta] A ≅ B] ->
    FundTyEq (ta := ta) Γ A B.
  Variable fundTmEq : forall Γ A t u, [Γ |-[ta] t ≅ u : A] ->
    FundTmEq (ta := ta) Γ A t u.
  Variable consInv : forall Γ A, [|-[ta] Γ,, A] ->
    Utils.prod ([|-[ta] Γ]) ([Γ |-[ta] A]).

  Lemma typing_subst_ty Γ A Δ σ : [Γ |-[ta] A] ->
    [|-[ta] Δ] -> [Δ |-[ta]s σ : Γ] -> [|-[ta] Γ] -> [Δ |-[ta] A[σ]].
  Proof.
    intros Ht HΔ Hσ wfΓ.
    eapply (Fundamental_subst fundTy fundTm consInv _ _ _ HΔ wfΓ) in Hσ as [].
    apply fundTy in Ht as [VΓ VA].
    unshelve eapply escape, VA ; tea.
    unshelve eapply irrelevanceSubst ; eassumption.
  Qed.

  Lemma typing_subst_tm Γ A t Δ σ : [Γ |-[ta] t : A] ->
    [|-[ta] Δ] -> [Δ |-[ta]s σ : Γ] -> [|-[ta] Γ] -> [Δ |-[ta] t[σ] : A[σ]].
  Proof.
    intros Ht HΔ Hσ wfΓ.
    eapply (Fundamental_subst fundTy fundTm consInv _ _ _ HΔ wfΓ) in Hσ as [].
    apply fundTm in Ht as [VΓ [VA] [Vt]].
    unshelve eapply escapeTerm, Vt ; tea.
    unshelve eapply irrelevanceSubst ; eassumption.
  Qed.

  Lemma typing_subst_ty_conv Γ A B Δ σ σ' :
    [Γ |-[ta] A ≅ B] -> [|-[ta] Δ] -> [Δ |-[ta]s σ ≅ σ' : Γ] ->
    [|-[ta] Γ] -> [Δ |-[ta] A[σ] ≅ B[σ']].
  Proof.
    intros Ht HΔ Hσ wfΓ.
    eapply (Fundamental_subst_conv fundTy fundTmEq consInv _ _ _ _ HΔ wfΓ)
      in Hσ as [].
    apply fundTyEq in Ht as [VΓ VA] ; cbn in *.
    unshelve eapply LogRelEscape.escapeEq.
    2: unshelve eapply VA ; tea; now eapply irrelevanceSubst.
  Qed.

  Lemma typing_subst_tm_conv Γ A t u Δ σ σ' :
    [Γ |-[ta] t ≅ u : A] -> [|-[ta] Δ] -> [Δ |-[ta]s σ ≅ σ' : Γ] ->
    [|-[ta] Γ] -> [Δ |-[ta] t[σ] ≅ u[σ'] : A[σ]].
  Proof.
    intros Ht HΔ Hσ wfΓ.
    eapply (Fundamental_subst_conv fundTy fundTmEq consInv _ _ _ _ HΔ wfΓ)
      in Hσ as [? Vσ].
    apply fundTmEq in Ht as [VΓ VA Vtu] ; cbn in *.
    eapply (irrelevanceSubst _ VΓ _ HΔ) in Vσ; instValid Vσ; now escape.
  Qed.

End FundamentalSubstTyping.
