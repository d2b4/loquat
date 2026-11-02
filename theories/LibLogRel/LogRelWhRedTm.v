(** Access to the weak-head normal forms of the reducibility of terms
    at the universe, neutral types and the empty type, and of neutrals
    at any type, for the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms.
    The facts of weak-head normal forms it uses are the classes
    WhRedLaws (LibLogRel.GenericDeterminism) and WhTypeLaws
    (LibLogRel.LogRelWhRedTy).

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Universe.v, Ne.v, Empty.v and
    Helper.v at commit 9ca549d: whred, whredL and whredR of URedTm,
    whredL and whredR of neRedTmEq, NeNf and EmptyRedTmEq, and the
    instances of WhRedTm and WhRedTmRel built from them. Moved here
    from the copies of those files in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term
    formers found by instance resolution (LibLogRel.TermFormers), the
    normal-form constructors replaced by the fields of WhRedLaws and
    WhTypeLaws, and each proof by tactics written as a term.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdConvTermProperties,
    LibLogRel.GenericDeterminism, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelUniverse, LibLogRel.LogRelNe, LibLogRel.LogRelEmpty,
    LibLogRel.LogRelDef, LibLogRel.LogRelWhRedTy,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  ConvNeuBaseProperties RedTermBaseProperties SigIdConvTermProperties
  GenericDeterminism LogRelPrelude LogRelUniverse LogRelNe LogRelEmpty LogRelDef
  LogRelWhRedTy.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Set Universe Polymorphism.

Section WhRedTm.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType : term -> Set} {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTypeLaws isType isPosType whne}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}.

  (** *** The universe *)

  Definition URedTm_whred {l} {Γ : list term} {t : term}
    (h : URedTm (term := term) (U := U) (isType := isType) l Γ t) :
    TermRedWhnf whnf Γ U t :=
    {| tmred_whnf_red := URedTm.red h ;
       tmred_whnf_whnf := whnf_of_isType (URedTm.type h) |}.

  Definition URedTm_whredL {l} {rec : forall l', l' << l ->
      list term -> term -> term -> (term -> term -> Type) -> Type}
    {Γ : list term} {t u A B : term} {R : URedTy (term := term) (U := U) l Γ A B}
    (h : URedTmEq (term := term) (U := U) (isType := isType) rec Γ A B R t u) :
    TermRedWhnf whnf Γ U t :=
    URedTm_whred (URedTm.redL h).

  Definition URedTm_whredR {l} {rec : forall l', l' << l ->
      list term -> term -> term -> (term -> term -> Type) -> Type}
    {Γ : list term} {t u A B : term} {R : URedTy (term := term) (U := U) l Γ A B}
    (h : URedTmEq (term := term) (U := U) (isType := isType) rec Γ A B R t u) :
    TermRedWhnf whnf Γ U u :=
    URedTm_whred (URedTm.redR h).

  Definition URedTmWhRed {Γ l} :
    WhRedTm (whnf := whnf) Γ U (URedTm (term := term) (U := U) (isType := isType) l Γ) :=
    fun t => URedTm_whred.

  Definition URedTmEqWhRedRel {Γ l A B} (UA : URedTy (term := term) (U := U) l Γ A B) :
    WhRedTmRel (whnf := whnf) Γ U
      (URedTmEq (term := term) (U := U) (isType := isType)
        (LogRelRec (isType := isType) l) Γ A B UA) :=
    {| whredtmL := fun t u Rtu => URedTm_whredL Rtu ;
       whredtmR := fun t u Rtu => URedTm_whredR Rtu ;
       whredtm_conv := fun t u h => URedTm.eq h |}.

  (** *** Neutrals at neutral types *)

  Definition neRedTmEq_whredL {Γ : list term} {t u A B : term}
    {R : neRedTy (term := term) (U := U) Γ A B} (h : neRedTmEq R t u) :
    TermRedWhnf whnf Γ (neRedTy.tyL R) t :=
    {| tmred_whnf_red := neRedTmEq.redL h ;
       tmred_whnf_whnf := whnf_of_whne (convneu_whne (neRedTmEq.eq h)) |}.

  Definition neRedTmEq_whredR {Γ : list term} {t u A B : term}
    {R : neRedTy (term := term) (U := U) Γ A B} (h : neRedTmEq R t u) :
    TermRedWhnf whnf Γ (neRedTy.tyL R) u :=
    {| tmred_whnf_red := neRedTmEq.redR h ;
       tmred_whnf_whnf := whnf_of_whne (convneu_whne
         (PER_Symmetric (PER := convneu_equiv) _ _ (neRedTmEq.eq h))) |}.

  Definition neRedTmWhRedTm {Γ A B} (R : neRedTy (term := term) (U := U) Γ A B) :
    WhRedTmRel (whnf := whnf) Γ (neRedTy.tyL R) (neRedTmEq R) :=
    {| whredtmL := fun t u Rtu => neRedTmEq_whredL Rtu ;
       whredtmR := fun t u Rtu => neRedTmEq_whredR Rtu ;
       whredtm_conv := fun t u h => convtm_convneu (Γ := Γ)
         (isPosType_whne (convneu_whne (neRedTy.eq R))) (neRedTmEq.eq h) |}.

  (** *** Neutrals at any type *)

  Definition NeNf_whredL {Γ : list term} {t u A : term}
    (h : NeNf.RedTmEq (term := term) Γ A t u) : TermRedWhnf whnf Γ A t :=
    {| tmred_whnf_red := redtmwf_refl (NeNf.tyL h) ;
       tmred_whnf_whnf := whnf_of_whne (convneu_whne (NeNf.conv h)) |}.

  Definition NeNf_whredR {Γ : list term} {t u A : term}
    (h : NeNf.RedTmEq (term := term) Γ A t u) : TermRedWhnf whnf Γ A u :=
    {| tmred_whnf_red := redtmwf_refl (NeNf.tyR h) ;
       tmred_whnf_whnf := whnf_of_whne (convneu_whne
         (PER_Symmetric (PER := convneu_equiv) _ _ (NeNf.conv h))) |}.

  Definition NeNfWhRedTm {Γ A} (posA : isPosType A) :
    WhRedTmRel (whnf := whnf) Γ A (NeNf.RedTmEq (term := term) Γ A) :=
    {| whredtmL := fun t u Rtu => NeNf_whredL Rtu ;
       whredtmR := fun t u Rtu => NeNf_whredR Rtu ;
       whredtm_conv := fun t u h => convtm_convneu (Γ := Γ) posA (NeNf.conv h) |}.

  (** *** The empty type *)

  Definition EmptyRedTmEq_whredL {Γ : list term} {t u : term}
    (h : EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := Empty) Γ t u) :
    TermRedWhnf whnf Γ Empty t :=
    {| tmred_whnf_red := EmptyRedTmEq.redL h ;
       tmred_whnf_whnf := (NeNf_whredL (EmptyRedTmEq.eq h)).(tmred_whnf_whnf) |}.

  Definition EmptyRedTmEq_whredR {Γ : list term} {t u : term}
    (h : EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := Empty) Γ t u) :
    TermRedWhnf whnf Γ Empty u :=
    {| tmred_whnf_red := EmptyRedTmEq.redR h ;
       tmred_whnf_whnf := (NeNf_whredR (EmptyRedTmEq.eq h)).(tmred_whnf_whnf) |}.

  Definition EmptyRedTmEqWhRed {Γ} :
    WhRedTmRel (whnf := whnf) Γ Empty
      (EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := Empty) Γ) :=
    {| whredtmL := fun t u Rtu => EmptyRedTmEq_whredL Rtu ;
       whredtmR := fun t u Rtu => EmptyRedTmEq_whredR Rtu ;
       whredtm_conv := fun t u h =>
         convtm_convneu (Γ := Γ) isPosType_Empty (NeNf.conv (EmptyRedTmEq.eq h)) |}.

End WhRedTm.

(** The instances are given by refinement, as in LibLogRel.LogRelWhRedTy,
    under the class alone, since a goal may name the relation through
    the logical relation's packs, which refinement unfolds.
    NeNfWhRedTm asks for a positive type and is not one. *)

#[export] Hint Extern 0 (WhRedTm _ _ _) =>
  notypeclasses refine URedTmWhRed : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (URedTmEqWhRedRel _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (neRedTmWhRedTm _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine EmptyRedTmEqWhRed : typeclass_instances.
