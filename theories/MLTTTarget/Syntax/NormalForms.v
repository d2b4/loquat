(** Weak-head normal forms and neutral terms of D5, the restricted
    classes of normal forms at each type former, and the uniqueness of
    their witnesses.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/NormalForms.v at commit 9ca549d. Canonical forms and
    stacks are in MLTTTarget.Syntax.NormalFormsCanonical, and the
    renaming lemmas in MLTTTarget.Syntax.NormalFormsRen. The normal
    forms of codes, of decoding, of lifts, of unit, of booleans and of
    sums are written here, and so are the instances that give
    LibLogRel.Syntax.Lifts its formers and laws at these terms.

    System: MLTTTarget. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    LibLogRel.TermFormers, LibLogRel.Syntax.Lifts,
    MLTTTarget.AutoSubst.Extra, MLTTTarget.Syntax.Context, Stdlib,
    Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget.AutoSubst Require Import Extra.
From Loquat.MLTTTarget.Syntax Require Import Context.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.Syntax Require Import Lifts.

(** ** Weak-head normal forms and neutrals. *)

(** Whether a term is a lift. The decoding of a lifted neutral code
    reduces, so a neutral decoding is one of a neutral that is not a
    lift. *)
Definition isLift (t : term) : bool :=
  match t with
  | cLift _ => true
  | _ => false
  end.

Inductive whnf : term -> Type :=
  | whnf_tSort {s} : whnf (tSort s)
  | whnf_tProd {A B} : whnf (tProd A B)
  | whnf_tLambda {A t} : whnf (tLambda A t)
  | whnf_tNat : whnf tNat
  | whnf_tZero : whnf tZero
  | whnf_tSucc {n} : whnf (tSucc n)
  | whnf_tEmpty : whnf tEmpty
  | whnf_tSig {A B} : whnf (tSig A B)
  | whnf_tPair {A B a b} : whnf (tPair A B a b)
  | whnf_tId {A x y} : whnf (tId A x y)
  | whnf_tRefl {A x} : whnf (tRefl A x)
  | whnf_tUnit : whnf tUnit
  | whnf_tTt : whnf tTt
  | whnf_tBool : whnf tBool
  | whnf_tTrue : whnf tTrue
  | whnf_tFalse : whnf tFalse
  | whnf_tSum {A B} : whnf (tSum A B)
  | whnf_tInl {A B a} : whnf (tInl A B a)
  | whnf_tInr {A B b} : whnf (tInr A B b)
  | whnf_cU {l j} : whnf (cU l j)
  | whnf_cNat {l} : whnf (cNat l)
  | whnf_cEmpty {l} : whnf (cEmpty l)
  | whnf_cProd {a b} : whnf (cProd a b)
  | whnf_cSig {a b} : whnf (cSig a b)
  | whnf_cId {a x y} : whnf (cId a x y)
  | whnf_cUnit {l} : whnf (cUnit l)
  | whnf_cBool {l} : whnf (cBool l)
  | whnf_cSum {a b} : whnf (cSum a b)
  | whnf_whne {n} : whne n -> whnf n
with whne : term -> Type :=
  | whne_tRel {v} : whne (tRel v)
  | whne_tApp {n t} : whne n -> whne (tApp n t)
  | whne_tNatElim {P hz hs n} : whne n -> whne (tNatElim P hz hs n)
  | whne_tEmptyElim {P e} : whne e -> whne (tEmptyElim P e)
  | whne_tFst {p} : whne p -> whne (tFst p)
  | whne_tSnd {p} : whne p -> whne (tSnd p)
  | whne_tIdElim {A x P hr y e} : whne e -> whne (tIdElim A x P hr y e)
  | whne_tBoolElim {P ht hf b} : whne b -> whne (tBoolElim P ht hf b)
  | whne_tSumElim {A B P hl hr s} : whne s -> whne (tSumElim A B P hl hr s)
  | whne_tEl {n} : whne n -> isLift n = false -> whne (tEl n)
  | whne_cLift {n} : whne n -> whne (cLift n).

#[global] Hint Constructors whne whnf : gen_typing.

Equations Derive Signature for whne.

Ltac inv_whne :=
  repeat lazymatch goal with
    | H : whne _ |- _ =>
    try solve [inversion H] ; block H
  end; unblock.

Lemma neSort s : whne (tSort s) -> False.
Proof.
  inversion 1.
Qed.

Lemma nePi A B : whne (tProd A B) -> False.
Proof.
  inversion 1.
Qed.

Lemma neLambda A t : whne (tLambda A t) -> False.
Proof.
  inversion 1.
Qed.

#[global] Hint Resolve neSort nePi neLambda : gen_typing.

(** ** Restricted classes of normal forms *)

Inductive isType : term -> Type :=
  | UnivType {s} : isType (tSort s)
  | ProdType { A B} : isType (tProd A B)
  | NatType : isType tNat
  | EmptyType : isType tEmpty
  | SigType {A B} : isType (tSig A B)
  | IdType {A x y} : isType (tId A x y)
  | UnitType : isType tUnit
  | BoolType : isType tBool
  | SumType {A B} : isType (tSum A B)
  | NeType {A}  : whne A -> isType A.

Inductive isPosType : term -> Type :=
  | UnivPos {s} : isPosType (tSort s)
  | NatPos : isPosType tNat
  | EmptyPos : isPosType tEmpty
  | IdPos {A x y} : isPosType (tId A x y)
  | BoolPos : isPosType tBool
  | SumPos {A B} : isPosType (tSum A B)
  | NePos {A}  : whne A -> isPosType A.

(** The weak-head normal forms of a universe: codes and neutrals. *)
Inductive isCode : term -> Type :=
  | UCode {l j} : isCode (cU l j)
  | NatCode {l} : isCode (cNat l)
  | EmptyCode {l} : isCode (cEmpty l)
  | ProdCode {a b} : isCode (cProd a b)
  | SigCode {a b} : isCode (cSig a b)
  | IdCode {a x y} : isCode (cId a x y)
  | UnitCode {l} : isCode (cUnit l)
  | BoolCode {l} : isCode (cBool l)
  | SumCode {a b} : isCode (cSum a b)
  | NeCode {a} : whne a -> isCode a.

Inductive isFun : term -> Type :=
  | LamFun {A t} : isFun (tLambda A t)
  | NeFun  {f} : whne f -> isFun f.

Inductive isNat : term -> Type :=
  | ZeroNat : isNat tZero
  | SuccNat {t} : isNat (tSucc t)
  | NeNat {n} : whne n -> isNat n.

Inductive isPair : term -> Type :=
  | PairPair {A B a b} : isPair (tPair A B a b)
  | NePair {p} : whne p -> isPair p.

Inductive isId : term -> Type :=
  | ReflId {A a} : isId (tRefl A a)
  | NeId {n} : whne n -> isId n.

Inductive isBool : term -> Type :=
  | TrueBool : isBool tTrue
  | FalseBool : isBool tFalse
  | NeBool {n} : whne n -> isBool n.

Inductive isSum : term -> Type :=
  | InlSum {A B a} : isSum (tInl A B a)
  | InrSum {A B b} : isSum (tInr A B b)
  | NeSum {n} : whne n -> isSum n.

Definition isPosType_isType t (i : isPosType t) : isType t.
Proof. destruct i; now constructor. Defined. (* data: a witness in Set; matches and projections on it reduce *)

Coercion isPosType_isType : isPosType >-> isType.

Definition isType_whnf t (i : isType t) : whnf t.
Proof. destruct i; now constructor. Defined. (* data: a witness in Set; matches and projections on it reduce *)

Coercion isType_whnf : isType >-> whnf.

Definition isCode_whnf t (i : isCode t) : whnf t.
Proof. destruct i; now constructor. Defined. (* data: a witness in Set; matches and projections on it reduce *)

Coercion isCode_whnf : isCode >-> whnf.

Definition isFun_whnf t (i : isFun t) : whnf t.
Proof. destruct i; now constructor. Defined. (* data: a witness in Set; matches and projections on it reduce *)

Coercion isFun_whnf : isFun >-> whnf.

Definition isPair_whnf t (i : isPair t) : whnf t.
Proof. destruct i; now constructor. Defined. (* data: a witness in Set; matches and projections on it reduce *)

Coercion isPair_whnf : isPair >-> whnf.

Definition isNat_whnf t (i : isNat t) : whnf t :=
  match i with
  | ZeroNat => whnf_tZero
  | SuccNat => whnf_tSucc
  | NeNat n => whnf_whne n
  end.

Definition isId_whnf t (i : isId t) : whnf t :=
  match i with
  | ReflId => whnf_tRefl
  | NeId n => whnf_whne n
  end.

Definition isBool_whnf t (i : isBool t) : whnf t :=
  match i with
  | TrueBool => whnf_tTrue
  | FalseBool => whnf_tFalse
  | NeBool n => whnf_whne n
  end.

Definition isSum_whnf t (i : isSum t) : whnf t :=
  match i with
  | InlSum => whnf_tInl
  | InrSum => whnf_tInr
  | NeSum n => whnf_whne n
  end.

#[global] Hint Resolve isPosType_isType isType_whnf isCode_whnf isFun_whnf isNat_whnf isPair_whnf isId_whnf isBool_whnf isSum_whnf : gen_typing.
#[global] Hint Constructors isPosType isType isCode isFun isNat isId isBool isSum : gen_typing.

Equations Derive Signature for isNat.

Lemma isNat_zero (n : isNat tZero) : n = ZeroNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_succ t (n : isNat (tSucc t)) : n = SuccNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_ne t (n : isNat t) : whne t -> ∑ w, n = NeNat w.
Proof.
  intros w.
  depelim n.
  1-2: now inversion w.
  now eexists.
Qed.

Derive Signature for isId.

Lemma isId_refl A a (n : isId (tRefl A a)) : n = ReflId.
Proof.
  depelim n.
  1: reflexivity.
  inversion w ; cbn ; easy.
Qed.

Lemma isId_ne t (n : isId t) : whne t -> ∑ w, n = NeId w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1: inversion w.
  now eexists.
Qed.

(** * Unicity of witnesses *)

Definition whne_uniq {t} (w1 w2 : whne t) : w1 = w2.
Proof.
  induction w1; depelim w2; f_equal; eauto.
  apply Eqdep_dec.UIP_dec, Bool.bool_dec.
Qed.

Derive Signature for isType.

Definition isType_uniq {A} (w1 w2 : isType A) : w1 = w2.
Proof.
  destruct w1; depelim w2; try reflexivity; try solve [inv_whne].
  f_equal; now eapply whne_uniq.
Qed.

Lemma isNat_uniq {t} (p q : isNat t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isId_uniq {t} (p q : isId t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Derive Signature for isBool.
Derive Signature for isSum.

Lemma isBool_uniq {t} (p q : isBool t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isSum_uniq {t} (p q : isSum t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

(** ** The lift and the decoding as the formers of LibLogRel.Syntax.Lifts *)

(** The library's [lifts] and its laws, at these terms: the formers are
    these constructors, so that an elaborated [lifts n a] unfolds to
    [cLift], and the laws hold by computation. *)

#[export] Hint Extern 0 (HasLift _) => exact cLift : typeclass_instances.
#[export] Hint Extern 0 (HasEl _) => exact tEl : typeclass_instances.

#[export] Instance LiftLaws_term : LiftLaws (term := term) (Lift := cLift) (El := tEl).
Proof. split; reflexivity. Qed.

#[export] Instance WhneLiftLaw_term : WhneLiftLaw whne (Lift := cLift).
Proof. intros a; exact whne_cLift. Qed.
