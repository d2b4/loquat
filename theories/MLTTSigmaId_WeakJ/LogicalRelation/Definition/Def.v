(** The logical relation of D2-W: the data of each case, named for this
    system's terms (natural numbers and identity types included), an inductive relation bundling the reducibility of
    each type former, and its closure by levels.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Prelude.v, Universe.v, Ne.v,
    Pi.v, Sig.v, Empty.v, Nat.v, Id.v and Def.v at commit 9ca549d.
    The data of the cases are generic over the terms and come from
    LibLogRel's modules LogRelPrelude, LogRelWhRedTy, LogRelWhRedTm,
    WhRenLaws, LogRelUniverse, LogRelNe, LogRelNat, LogRelId, LogRelPi,
    LogRelSig and LogRelEmpty, which this file re-exports and names for
    this system's terms; level_unique, NatRedEqInduction, the mutual
    induction on numerals and neutrals, and IdPropEq_isId, headline
    theorems, are stated here.
    The relation and its closure by levels are generic over the terms
    and come from LibLogRel.LogRelDef, which this file re-exports; the
    term formers they take are the instances of LibLogRel.TermFormers
    given in GenericTyping.v. The folding lemmas are generic over the
    terms too and come from LibLogRel.LogRelFold, also re-exported;
    redTyRecFwd, a headline theorem, is restated here and proved by the
    library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.LibLogRel Require Export LogRelPrelude LogRelWhRedTy
  LogRelWhRedTm WhRenLaws LogRelUniverse LogRelNe LogRelNat LogRelId
  LogRelPi LogRelSig LogRelEmpty LogRelDef LogRelFold.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of natural number type *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelNat; they are named here for this system's natural
    numbers. *)
Notation NatRedTy := (LogRelNat.NatRedTy.NatRedTy (term := term) (Nat := tNat)).
Notation NatRedTmEq :=
  (LogRelNat.NatRedTmEq.NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero)
    (Succ := tSucc)).
Notation NatPropEq :=
  (LogRelNat.NatRedTmEq.NatPropEq (term := term) (Nat := tNat) (Zero := tZero)
    (Succ := tSucc)).

Notation "[ Γ ||-Nat A ≅ B ]" := (NatRedTy Γ A B) (at level 0, Γ, A at level 50).

Module NatRedTmEq.
Section NatRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context}.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma NatPropEq_isNat {t t' : term} :
      NatPropEq Γ t t' -> isNat t × isNat t'.
    Proof.
      intros [| |?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

  End Def.

Let _NatRedEqInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := LogRelNat.NatRedTmEq._NatRedEqInduction (term := term)
        (Nat := tNat) (Zero := tZero) (Succ := tSucc) (Γ := Γ));
      let ind_ty := type of ind in
      exact ind_ty).

Let NatRedEqInductionType :=
  ltac: (let ind := eval cbv delta [_NatRedEqInductionType] zeta
    in _NatRedEqInductionType in
    let ind' := polymorphise ind in
  exact ind').

(* KM: looks like there is a bunch of polymorphic universes appearing there... *)
Lemma NatRedEqInduction : NatRedEqInductionType.
Proof.
  intros PRedEq PPropEq **; split;
    now apply (LogRelNat.NatRedTmEq._NatRedEqInduction PRedEq PPropEq).
Defined. (* computes: an eliminator, which reduces on constructors *)

End NatRedTmEq.
End NatRedTmEq.

Export NatRedTmEq(NatRedEqInduction, NatPropEq_isNat).

Notation "[ Γ ||-Nat t ≅ u :Nat]" := (NatRedTmEq Γ t u).  (* (at level 0, Γ, t, u, A, RA at level 50). *)

(** ** Logical relation for Identity types *)

(** The records and IdPropEq are generic over the terms and come from
    LibLogRel.LogRelId; they are named here for this system's identity
    type and reflexivity. *)
Notation IdRedTyPack := (LogRelId.IdRedTyPack.IdRedTyPack (term := term) (Id := tId)).
Notation IdPropEq :=
  (LogRelId.IdRedTmEq.IdPropEq (term := term) (Id := tId) (Refl := tRefl)).
Notation IdRedTmEq :=
  (LogRelId.IdRedTmEq.IdRedTmEq (term := term) (Id := tId) (Refl := tRefl)).

Module IdRedTmEq.
Section Def.
  Context `{GenericTypingProperties} {Γ : context} {A B : term}
    {IA : IdRedTyPack Γ A B}.

  Lemma IdPropEq_isId {t t'} : IdPropEq IA t t' -> isId t × isId t'.
  Proof.
    intros [|?? []]; split; constructor.
    all: eapply convneu_whne; eassumption + now symmetry.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)
End Def.
End IdRedTmEq.

Export IdRedTmEq(IdPropEq_isId).

(** ** Uniform interface to access the wh normal form of type/term reducibility relations *)

(** The access to the weak-head normal forms of the reducibility of the
    universe, neutral types, natural numbers and the empty type, and of
    terms at them but the natural numbers, is generic over the terms
    and comes from LibLogRel.LogRelWhRedTy and LibLogRel.LogRelWhRedTm,
    which this file re-exports; it uses these facts of this system's
    weak-head normal types, and the instance WhRedLaws_term of
    GenericDeterminism.v. *)

#[export] Instance WhTypeLaws_term : WhTypeLaws isType isPosType whne :=
  {| isType_U := UnivType ; isType_Prod _ _ := ProdType ;
     isType_Nat := NatType ; isType_Empty := EmptyType ;
     isType_Sig _ _ := SigType ; isType_Id _ _ _ := IdType ;
     isType_whne _ := NeType ;
     isPosType_U := UnivPos ; isPosType_Nat := NatPos ;
     isPosType_Empty := EmptyPos ; isPosType_Id _ _ _ := IdPos ;
     isPosType_whne _ := NePos |}.

(** Weak-head normal forms are stable under renaming
    (LibLogRel.WhRenLaws), by Syntax/NormalFormsRen.v. *)

#[export] Instance WhRenLaws_term : WhRenLaws isType isPosType whnf whne :=
  {| whne_ren_iff := whne_ren ; whnf_ren_iff := whnf_ren ;
     isType_ren_iff := isType_ren ; isPosType_ren_iff := isPosType_ren |}.

(** The records are generic over the terms and come from
    LibLogRel.LogRelUniverse; they are named here for this system's
    universe and weak-head normal types. *)
Notation URedTy := (LogRelUniverse.URedTy.URedTy (term := term) (U := U)).
Notation URedTm :=
  (LogRelUniverse.URedTm.URedTm (term := term) (U := U) (isType := isType)).
Notation URedTmEq :=
  (LogRelUniverse.URedTm.URedTmEq (term := term) (U := U) (isType := isType)).

(** ** Reducibility of the universe *)

Notation "[ Γ ||-U< l > A ≅ B ]" := (URedTy l Γ A B) (at level 0, Γ, l, A, B at level 50).

Import EqNotations.

Lemma level_unique `{ta : tag} `{!WfType ta} `{!RedType ta} `{WfContext ta}
  {Γ lA lB l A A' B B'}
  (RA : [Γ ||-U<lA> A ≅ A'])
  (RB : [Γ ||-U<lB> B ≅ B'])
  (RAB : [Γ ||-U<l> A ≅ B]) : RA.(URedTy.level) = RB.(URedTy.level).
Proof.
  (* If we introduce more universes this lemma should still hold because
    RAB entails that A ⤳* U RAB.(level), B ⤳* U RAB.(level)
    also A ⤳* RA.(level) and B ⤳* RB.(level) and by determinism of reduction
    RA.(level) = RAB.(level) = RB.(level)
  *)
  destruct RA as [? []], RB as [? []]; reflexivity.
Qed.

Notation "[ R | Γ ||-U t ≅ u : A | l ]" := (URedTmEq R Γ A _ l t u) (at level 0, R, Γ, t, u, A, l at level 50).
Notation "[ R | Γ ||-U t ≅ u : A ≅ B | l ]" := (URedTmEq R Γ A B l t u) (at level 0, R, Γ, t, u, A, B, l at level 50).

(** ** Reducibility of neutral types *)

(** The record is generic over the terms and comes from
    LibLogRel.LogRelNe; it is named here for this system's universe. *)
Notation neRedTy := (LogRelNe.neRedTy.neRedTy (term := term) (U := U)).

Notation "[ Γ ||-ne A ≅ B ]" := (neRedTy Γ A B).

Notation "[ Γ ||-ne t ≅ u : A | R ] " := (neRedTmEq (Γ:=Γ) (A:=A) R t u).

(** ** Reducibility of neutrals at an arbitrary type *)

Notation "[ Γ ||-NeNf k ≅ l : A ]" := (NeNf.RedTmEq Γ A k l) (at level 0, Γ, k, l, A at level 50).

(** ** Reducibility of product types *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelPi; they are named here for this system's Π, λ and
    application. *)
Notation PiRedTmEq :=
  (LogRelPi.PiRedTmEq.PiRedTmEq (term := term) (Prod := tProd) (Lam := tLambda)
    (App := tApp)).

(** ** Reducibility of dependent sum types *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelSig; they are named here for this system's Σ, pairs
    and projections. *)
Notation SigRedTmEq :=
  (LogRelSig.SigRedTmEq.SigRedTmEq (term := term) (Sig := tSig) (Pair := tPair)
    (Fst := tFst) (Snd := tSnd)).

(** ** Reducibility of empty type *)

(** The records are generic over the terms and come from
    LibLogRel.LogRelEmpty; they are named here for this system's empty
    type. *)
Notation EmptyRedTy := (LogRelEmpty.EmptyRedTy.EmptyRedTy (term := term) (Empty := tEmpty)).
Notation EmptyRedTmEq :=
  (LogRelEmpty.EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := tEmpty)).

Notation "[ Γ ||-Empty A ≅ B ]" := (EmptyRedTy Γ A B) (at level 0, Γ, A at level 50).

Notation "[ Γ ||-Empty t ≅ u :Empty]" := (EmptyRedTmEq Γ t u).  (* (at level 0, Γ, t, u at level 50). *)

(** ** Folding and unfolding lemmas of the logical relation wrt levels *)

(** The lemmas come from LibLogRel.LogRelFold; redTyRecFwd, a headline
    theorem, is stated here for this system's logical relation. *)

Section LogRelRecFoldLemmas.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Lemma redTyRecFwd@{i j k l} {l Γ U0 U1 A B} (h : [Γ ||-U<l> U0 ≅ U1]) :
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B] ->
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B].
  Proof. exact (LogRelFold.redTyRecFwd h). Defined. (* data: a witness in Type; matches and projections on it reduce *)

End LogRelRecFoldLemmas.
