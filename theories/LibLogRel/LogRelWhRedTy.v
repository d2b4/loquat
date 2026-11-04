(** Access to the weak-head normal forms of the reducibility of the
    universe, neutral types, natural numbers and the empty type, for the
    logical relation of the systems built from LogRel-Coq that have Σ
    and identity types, generic over the terms. The facts of weak-head
    normal types it uses are the class WhTypeLaws, of which each
    system's LogicalRelation/Definition/Prelude.v gives an instance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Universe.v, Ne.v, Nat.v and
    Empty.v at commit 9ca549d: whredL and whredR of URedTy, neRedTy,
    NatRedTy and EmptyRedTy, and the instances of WhRedTyRel built
    from them. Moved here from the copies of those files in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter, the term
    formers found by instance resolution (LibLogRel.TermFormers), the
    normal-form constructors replaced by the fields of WhTypeLaws,
    written here, and each proof by gen_typing written with the fields
    it uses.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.SigIdConvTermProperties, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelUniverse, LibLogRel.LogRelNe, LibLogRel.LogRelNat,
    LibLogRel.LogRelEmpty, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties ConvTypeBaseProperties ConvNeuBaseProperties
  SigIdConvTermProperties LogRelPrelude LogRelUniverse LogRelNe LogRelNat
  LogRelEmpty.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

(** ** Weak-head normal types at the formers *)

(** The universe, Π types, the natural numbers, the empty type, Σ
    types, identity types and the neutrals are weak-head normal types,
    and the universe, the natural numbers, the empty type, identity
    types and the neutrals are positive types. *)

Class WhTypeLaws {term : Set} (isType isPosType whne : term -> Type)
  `{U : HasU term} `{Prod : HasProd term} `{Nat : HasNat term}
  `{Empty : HasEmpty term} `{Sig : HasSig term} `{Id : HasId term} := {
  isType_U : isType U ;
  isType_Prod {A B} : isType (Prod A B) ;
  isType_Nat : isType Nat ;
  isType_Empty : isType Empty ;
  isType_Sig {A B} : isType (Sig A B) ;
  isType_Id {A x y} : isType (Id A x y) ;
  isType_whne {A} : whne A -> isType A ;
  isPosType_U : isPosType U ;
  isPosType_Nat : isPosType Nat ;
  isPosType_Empty : isPosType Empty ;
  isPosType_Id {A x y} : isPosType (Id A x y) ;
  isPosType_whne {A} : whne A -> isPosType A ;
}.

Section WhRedTy.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType isPosType whne : term -> Type}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}.

  (** *** The universe *)

  Definition URedTy_whredL {l} {Γ : list term} {A B : term}
    (h : URedTy (term := term) (U := U) l Γ A B) : TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := URedTy.redL h ; tyred_whnf_isType := isType_U |}.

  Definition URedTy_whredR {l} {Γ : list term} {A B : term}
    (h : URedTy (term := term) (U := U) l Γ A B) : TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := URedTy.redR h ; tyred_whnf_isType := isType_U |}.

  Definition URedTyWhRedTy {Γ l} :
    WhRedTyRel (isType := isType) Γ (URedTy (term := term) (U := U) l Γ) :=
    {| whredtyL := fun A B RAB => URedTy_whredL RAB ;
       whredtyR := fun A B RAB => URedTy_whredR RAB ;
       whredty_conv := fun A B h =>
         convty_uni (wfc_wft (tyr_wf_r (URedTy.redL h))) |}.

  (** *** Neutral types *)

  Definition neRedTy_whredL {Γ : list term} {A B : term}
    (h : neRedTy (term := term) (U := U) Γ A B) : TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := neRedTy.redL h ;
       tyred_whnf_isType := isType_whne (convneu_whne (neRedTy.eq h)) |}.

  Definition neRedTy_whredR {Γ : list term} {A B : term}
    (h : neRedTy (term := term) (U := U) Γ A B) : TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := neRedTy.redR h ;
       tyred_whnf_isType :=
         isType_whne (convneu_whne
           (PER_Symmetric (PER := convneu_equiv) _ _ (neRedTy.eq h))) |}.

  Definition neRedTyWhRedTy {Γ} :
    WhRedTyRel (isType := isType) Γ (neRedTy (term := term) (U := U) Γ) :=
    {| whredtyL := fun A B RAB => neRedTy_whredL RAB ;
       whredtyR := fun A B RAB => neRedTy_whredR RAB ;
       whredty_conv := fun A B h =>
         convty_term (convtm_convneu (Γ := Γ) isPosType_U (neRedTy.eq h)) |}.

  (** *** Natural numbers *)

  Definition NatRedTy_whredL {Γ : list term} {A B : term}
    (h : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B) :
    TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := NatRedTy.redL h ; tyred_whnf_isType := isType_Nat |}.

  Definition NatRedTy_whredR {Γ : list term} {A B : term}
    (h : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B) :
    TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := NatRedTy.redR h ; tyred_whnf_isType := isType_Nat |}.

  Definition WhRedTyNatRedTy {Γ} :
    WhRedTyRel (isType := isType) Γ (NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ) :=
    {| whredtyL := fun A B RAB => NatRedTy_whredL RAB ;
       whredtyR := fun A B RAB => NatRedTy_whredR RAB ;
       whredty_conv := fun A B h =>
         convty_term (convtm_nat (wfc_wft (tyr_wf_r (NatRedTy.redL h)))) |}.

  (** *** The empty type *)

  Definition EmptyRedTy_whredL {Γ : list term} {A B : term}
    (h : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B) :
    TypeRedWhnf isType Γ A :=
    {| tyred_whnf_red := EmptyRedTy.redL h ; tyred_whnf_isType := isType_Empty |}.

  Definition EmptyRedTy_whredR {Γ : list term} {A B : term}
    (h : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B) :
    TypeRedWhnf isType Γ B :=
    {| tyred_whnf_red := EmptyRedTy.redR h ; tyred_whnf_isType := isType_Empty |}.

  Definition WhRedTyEmptyRedTy {Γ} :
    WhRedTyRel (isType := isType) Γ (EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ) :=
    {| whredtyL := fun A B RAB => EmptyRedTy_whredL RAB ;
       whredtyR := fun A B RAB => EmptyRedTy_whredR RAB ;
       whredty_conv := fun A B h =>
         convty_term (convtm_empty (wfc_wft (tyr_wf_r (EmptyRedTy.redL h)))) |}.

End WhRedTy.

(** The instances are given by refinement, since resolution does not
    unfold the classes of the formers, such as HasU, and so does not
    match a former with a system's term. *)

#[export] Hint Extern 0 (WhRedTyRel _ (URedTy.URedTy _ _)) =>
  notypeclasses refine URedTyWhRedTy : typeclass_instances.
#[export] Hint Extern 0 (WhRedTyRel _ (neRedTy.neRedTy _)) =>
  notypeclasses refine neRedTyWhRedTy : typeclass_instances.
#[export] Hint Extern 0 (WhRedTyRel _ (NatRedTy.NatRedTy _)) =>
  notypeclasses refine WhRedTyNatRedTy : typeclass_instances.
#[export] Hint Extern 0 (WhRedTyRel _ (EmptyRedTy.EmptyRedTy _)) =>
  notypeclasses refine WhRedTyEmptyRedTy : typeclass_instances.
