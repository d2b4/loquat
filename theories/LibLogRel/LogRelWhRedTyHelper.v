(** Access to the weak-head normal forms of the reducibility of Π, Σ
    and identity types, for the logical relation of the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms. The facts of weak-head normal types it uses are the fields
    isType_Prod, isType_Sig and isType_Id of the class WhTypeLaws
    (LibLogRel.LogRelWhRedTy).

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Helper.v at commit 9ca549d:
    whredL and whredR of PiRedTy, SigRedTy and IdRedTy, and the
    instances of WhRedTyRel built from them. Moved here from the copies
    of Helper.v and HelperSigId.v in MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), the normal-form constructors
    replaced by the fields of WhTypeLaws, and each proof by tactics
    written as a term.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelPoly, LibLogRel.LogRelHelper,
    LibLogRel.LogRelHelperId, LibLogRel.LogRelWhRedTy,
    LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPrelude LogRelPoly LogRelHelper LogRelHelperId LogRelWhRedTy.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Set Universe Polymorphism.

Section WhRedTyHelper.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType whne : term -> Type}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}.

  (** *** Π types *)

  Definition PiRedTy_whredL {Γ : list term} {l} {A B : term}
    (h : PiRedTy Γ l A B) : TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := ParamRedTyPack.red (ParamRedTy.redL h) ;
       tyred_whnf_isType := isType_Prod |}.

  Definition PiRedTy_whredR {Γ : list term} {l} {A B : term}
    (h : PiRedTy Γ l A B) : TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := ParamRedTyPack.red (ParamRedTy.redR h) ;
       tyred_whnf_isType := isType_Prod |}.

  Definition PiRedTyWhRedTy {Γ l} :
    WhRedTyRel (isType := isType) Γ (PiRedTy Γ l) :=
    {| whredtyL := fun A B RAB => PiRedTy_whredL RAB ;
       whredtyR := fun A B RAB => PiRedTy_whredR RAB ;
       whredty_conv := fun A B h => ParamRedTy.eq h |}.

  (** *** Σ types *)

  Definition SigRedTy_whredL {Γ : list term} {l} {A B : term}
    (h : SigRedTy Γ l A B) : TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := ParamRedTyPack.red (ParamRedTy.redL h) ;
       tyred_whnf_isType := isType_Sig |}.

  Definition SigRedTy_whredR {Γ : list term} {l} {A B : term}
    (h : SigRedTy Γ l A B) : TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := ParamRedTyPack.red (ParamRedTy.redR h) ;
       tyred_whnf_isType := isType_Sig |}.

  Definition SigRedTyWhRedTy {Γ l} :
    WhRedTyRel (isType := isType) Γ (SigRedTy Γ l) :=
    {| whredtyL := fun A B RAB => SigRedTy_whredL RAB ;
       whredtyR := fun A B RAB => SigRedTy_whredR RAB ;
       whredty_conv := fun A B h => ParamRedTy.eq h |}.

  (** *** Identity types *)

  Definition IdRedTy_whredL {Γ : list term} {l} {A B : term}
    (h : IdRedTy Γ l A B) : TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := IdRedTy.redL h ; tyred_whnf_isType := isType_Id |}.

  Definition IdRedTy_whredR {Γ : list term} {l} {A B : term}
    (h : IdRedTy Γ l A B) : TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := IdRedTy.redR h ; tyred_whnf_isType := isType_Id |}.

  Definition IdRedTyWhRedTy {Γ l} :
    WhRedTyRel (isType := isType) Γ (IdRedTy Γ l) :=
    {| whredtyL := fun A B RAB => IdRedTy_whredL RAB ;
       whredtyR := fun A B RAB => IdRedTy_whredR RAB ;
       whredty_conv := fun A B h => IdRedTy.eq h |}.

End WhRedTyHelper.

(** The instances are given by refinement, since resolution does not
    unfold the classes of the formers, such as HasProd, and so does not
    match a former with a system's term. *)

#[export] Hint Extern 0 (WhRedTyRel _ (PiRedTy _ _)) =>
  notypeclasses refine PiRedTyWhRedTy : typeclass_instances.
#[export] Hint Extern 0 (WhRedTyRel _ (SigRedTy _ _)) =>
  notypeclasses refine SigRedTyWhRedTy : typeclass_instances.
#[export] Hint Extern 0 (WhRedTyRel _ (IdRedTy.IdRedTy _ _)) =>
  notypeclasses refine IdRedTyWhRedTy : typeclass_instances.
