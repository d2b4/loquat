(** The inversion principles of the logical relation of the systems
    built from LogRel-Coq that have Σ and identity types, generic over
    the terms: a reducible type whose weak-head normal form has a given
    head is reducible by the case of the relation for that head, and a
    reducible type already in weak-head normal form at a given type
    former is reducible by that former's case. The
    library cannot match on a system's weak-head normal types, so the
    heads are the inductive TypeHead, and each system reads a head off
    a witness of its isType by an instance of TypeHeadLaws, which
    computes on its constructors. Each system's
    LogicalRelation/Inversion.v gives that instance and re-exports this
    file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Induction.v at commit 9ca549d: invLRTyEqL,
    invLREqL, invLREqL_whred, invLREqL_whred', invLRU, invLRne, invLRΠ,
    invLRΣ and invLRId. Moved here from the
    copies of Inversion.v in MLTTSigmaId and MLTTSigmaId_WeakJ, with the
    terms made a parameter, the match on isType and the projections
    pidom to idrhs replaced by TypeHead and TypeHeadLaws, the
    untyped reduction a parameter, and the reflexive reduction at a type
    former, redIdAlg, replaced by redtywf_refl at the type's escape.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties and
    LibLogRel.SigIdRedTermProperties, LibLogRel.SigIdGenericConsequences,
    LibLogRel.GenericDeterminism, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, .LogRelUniverse, .LogRelNe, .LogRelPoly,
    .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig, .LogRelId, .LogRelDef,
    .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Set Universe Polymorphism.

(** ** Heads of weak-head normal types *)

Inductive TypeHead (term : Set) : Set :=
  | HeadU
  | HeadProd (dom cod : term)
  | HeadNat
  | HeadEmpty
  | HeadSig (dom cod : term)
  | HeadId (ty lhs rhs : term)
  | HeadNe (A : term).

Arguments HeadU {_}.
Arguments HeadProd {_}.
Arguments HeadNat {_}.
Arguments HeadEmpty {_}.
Arguments HeadSig {_}.
Arguments HeadId {_}.
Arguments HeadNe {_}.

(** The head of a weak-head normal type, read off a witness that it is
    one. A system defines tyHeadOf by matching on the witness, so that
    the inversions below compute on its constructors. *)

Class TypeHeadLaws {term : Set} (isType whne : term -> Type)
  `{U : HasU term} `{Prod : HasProd term} `{Nat : HasNat term}
  `{Empty : HasEmpty term} `{Sig : HasSig term} `{Id : HasId term} := {
  tyHeadOf {A} : isType A -> TypeHead term ;
  tyHeadOf_U (w : isType U) : tyHeadOf w = HeadU ;
  tyHeadOf_Prod {A B} (w : isType (Prod A B)) : tyHeadOf w = HeadProd A B ;
  tyHeadOf_Nat (w : isType Nat) : tyHeadOf w = HeadNat ;
  tyHeadOf_Empty (w : isType Empty) : tyHeadOf w = HeadEmpty ;
  tyHeadOf_Sig {A B} (w : isType (Sig A B)) : tyHeadOf w = HeadSig A B ;
  tyHeadOf_Id {A x y} (w : isType (Id A x y)) : tyHeadOf w = HeadId A x y ;
  tyHeadOf_whne {A} : whne A -> forall w : isType A, tyHeadOf w = HeadNe A ;
}.

(** ** Inversion principles *)

Section Inversions.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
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
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}.

  Definition invLRTyEqL {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) (h : TypeHead term) :=
    match h return Type with
    | HeadU => ∑ (h : URedTy (term := term) (U := U) l Γ A B), lr = LRU_ h
    | HeadProd dom cod => ∑ (h : [Γ ||-Π<l> A ≅ B]), [× lr = LRPi' h, h.(ParamRedTy.domL) = dom & h.(ParamRedTy.codL) = cod]
    | HeadNat => ∑ (h : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B), lr = LRNat_ l h
    | HeadEmpty => ∑ (h : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B), lr = LREmpty_ l h
    | HeadSig dom cod => ∑ (h : [Γ ||-Σ<l> A ≅ B]), [× lr = LRSig' h, h.(ParamRedTy.domL) = dom & h.(ParamRedTy.codL) = cod]
    | HeadId ty lhs rhs => ∑ (h : [Γ||-Id<l> A ≅ B]), [× lr = LRId' h, h.(IdRedTy.tyL) = ty, h.(IdRedTy.lhsL) = lhs & h.(IdRedTy.rhsL) = rhs]
    | HeadNe A' => ∑ (h : neRedTy (term := term) (U := U) Γ A B), lr = LRne_ l h × h.(neRedTy.tyL) = A'
    end.

  Lemma invLREqL {Γ l A B A'} (lr : [Γ ||-<l> A ≅ B]) (r : red A A') (w : isType A') :
    invLRTyEqL lr (tyHeadOf w).
  Proof.
    assert (e : A' = (whredtyL lr).(tyred_whnf)).
    { eapply red_whnf_det; [now eapply whnf_of_isType | eapply whnf_of_isType, tyred_whnf_isType | exact r |].
      eapply redtywf_red, tyred_whnf_red. }
    subst A'; clear r; revert w; caseLR lr; intros ? wt; cbn in wt |- *.
    all: first [rewrite (tyHeadOf_U wt) | rewrite (tyHeadOf_Prod wt) | rewrite (tyHeadOf_Nat wt)
      | rewrite (tyHeadOf_Empty wt) | rewrite (tyHeadOf_Sig wt) | rewrite (tyHeadOf_Id wt)
      | rewrite (tyHeadOf_whne (convneu_whne (neRedTy.eq _)) wt)].
    all: repeat esplit.
  Qed.

  Lemma invLREqL_whred {Γ l l' A A' B} (RAA' : [Γ ||-<l'> A ≅ A']) (lr : [Γ ||-<l> A ≅ B]) :
    invLRTyEqL lr (tyHeadOf (whredtyL RAA').(tyred_whnf_isType)).
  Proof. eapply invLREqL, redtywf_red, tyred_whnf_red. Qed.

  Lemma invLREqL_whred' {Γ l l' A B C} (RAB : [Γ ||-<l> A ≅ B]) (lr : [Γ ||-<l'> B ≅ C]) :
    invLRTyEqL lr (tyHeadOf (whredtyR RAB).(tyred_whnf_isType)).
  Proof. eapply invLREqL, redtywf_red, tyred_whnf_red. Qed.

  (** *** Inversion at a type former *)

  Lemma invLREq_whnf {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) (w : isType A) :
    invLRTyEqL lr (tyHeadOf w).
  Proof. eapply invLREqL, redtywf_red, redtywf_refl, escape, lr. Qed.

  Lemma invLRU {Γ l B} : [Γ ||-<l> hasU ≅ B] -> URedTy (term := term) (U := U) l Γ hasU B.
  Proof.
    intros lr; pose proof (invLREq_whnf lr isType_U) as i.
    rewrite tyHeadOf_U in i; now destruct i.
  Qed.

  Lemma invLRne {Γ l A B} : whne A -> [Γ ||-<l> A ≅ B] -> neRedTy (term := term) (U := U) Γ A B.
  Proof.
    intros ne lr; pose proof (invLREq_whnf lr (isType_whne ne)) as i.
    rewrite (tyHeadOf_whne ne) in i; now destruct i.
  Qed.

  Lemma invLRΠ {Γ l dom cod B} : [Γ ||-<l> Prod dom cod ≅ B] -> [Γ ||-Π<l> Prod dom cod ≅ B].
  Proof.
    intros lr; pose proof (invLREq_whnf lr isType_Prod) as i.
    rewrite tyHeadOf_Prod in i; now destruct i.
  Qed.

  Lemma invLRΣ {Γ l dom cod B} : [Γ ||-<l> Sig dom cod ≅ B] -> [Γ ||-Σ<l> Sig dom cod ≅ B].
  Proof.
    intros lr; pose proof (invLREq_whnf lr isType_Sig) as i.
    rewrite tyHeadOf_Sig in i; now destruct i.
  Qed.

  Lemma invLRId {Γ l A x y B} : [Γ ||-<l> Id A x y ≅ B] -> [Γ ||-Id<l> Id A x y ≅ B].
  Proof.
    intros lr; pose proof (invLREq_whnf lr isType_Id) as i.
    rewrite tyHeadOf_Id in i; now destruct i.
  Qed.

End Inversions.

(** In a hypothesis given by the inversion at a case of the relation,
    rewrite the head by the law of TypeHeadLaws for that case, which the
    library cannot compute. A neutral type's head is read off its left
    side (invLREqL_whred) or its right side (invLREqL_whred'). *)

Ltac invLRHead i :=
  cbn in i;
  first [rewrite (tyHeadOf_U _) in i | rewrite (tyHeadOf_Prod _) in i
    | rewrite (tyHeadOf_Nat _) in i | rewrite (tyHeadOf_Empty _) in i
    | rewrite (tyHeadOf_Sig _) in i | rewrite (tyHeadOf_Id _) in i
    | rewrite (tyHeadOf_whne (convneu_whne (neRedTy.eq _)) _) in i
    | rewrite (tyHeadOf_whne (convneu_whne
        (PER_Symmetric (PER := convneu_equiv) _ _ (neRedTy.eq _))) _) in i].
