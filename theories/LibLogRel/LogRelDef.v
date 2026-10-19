(** The logical relation of the systems built from LogRel-Coq that have
    Σ and identity types, an inductive relation bundling the
    reducibility of each type former, and its closure by levels,
    generic over the terms. The folding lemmas of that file stay in the
    systems, since redTyRecFwd is a headline theorem.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Def.v at commit 9ca549d.
    Moved here from the copies of that file in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers), substitution
    and variables reached by instance resolution, and the type of the
    reducibility relation written out in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelNe, LibLogRel.LogRelUniverse, LibLogRel.LogRelPi,
    LibLogRel.LogRelSig, LibLogRel.LogRelNat, LibLogRel.LogRelEmpty,
    LibLogRel.LogRelId, LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations NotationsLogRel
  LogRelPrelude LogRelNe LogRelUniverse LogRelPi LogRelSig LogRelNat LogRelEmpty
  LogRelId.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Definition of the logical relation *)

(** This simply bundles the different cases for reducibility already defined. *)

Unset Elimination Schemes.

Inductive LR@{i j k} {term : Set} {RenT : Ren1 (nat -> nat) term term}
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
  {l : TypeLevel}
  (rec : forall l', l' << l ->
    list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j})
: list term -> term -> term -> (term -> term -> Type@{j}) -> Type@{k} :=
  | LRU {Γ A B} (H : URedTy (term := term) (U := U) l Γ A B) :
      LR rec Γ A B (fun t u => URedTmEq (term := term) (U := U) (isType := isType) rec Γ A B H t u)
  | LRne {Γ A B} (neA : neRedTy (term := term) (U := U) Γ A B) :
      LR rec Γ A B (fun t u => neRedTmEq (term := term) (Γ := Γ) (A := A) neA t u)
  | LRPi {Γ : list term} {A B : term}
    (ΠA : PiRedTyPack@{j} (term := term) (Prod := Prod) Γ A B)
    (ΠAad : PiRedTyAdequate@{j k} (term := term) (Prod := Prod) (LR rec) ΠA) :
    LR rec Γ A B (PiRedTmEq.PiRedTmEq (term := term) (Prod := Prod) (Lam := Lam) (App := App) ΠA)
  | LRNat {Γ A B} (NA : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B) :
    LR rec Γ A B (NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ)
  | LREmpty {Γ A B} (NA : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B) :
    LR rec Γ A B (EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := Empty) Γ)
  | LRSig {Γ : list term} {A B : term}
    (ΣA : SigRedTyPack@{j} (term := term) (Sig := Sig) Γ A B)
    (ΣAad : SigRedTyAdequate@{j k} (term := term) (Sig := Sig) (LR rec) ΣA) :
    LR rec Γ A B
      (SigRedTmEq.SigRedTmEq (term := term) (Sig := Sig) (Pair := Pair) (Fst := Fst) (Snd := Snd) ΣA)
  | LRId {Γ A B}
    (IA : IdRedTyPack.IdRedTyPack@{j} (term := term) (Id := Id) Γ A B)
    (IAad : IdRedTyPack.IdRedTyAdequate@{j k} (term := term) (Id := Id) (LR rec) IA) :
    LR rec Γ A B (IdRedTmEq.IdRedTmEq (term := term) (Id := Id) (Refl := Refl) IA)
  .

Set Elimination Schemes.

(** ** Bundling of the logical relation *)

(** Boilerplate to make the relation look a bit better. *)

Section MoreDefs.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Definition rec0@{i j} (l' : TypeLevel) (h : l' << zero)
    : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j} :=
    match elim h with
    end.

  Definition LogRel0@{i j k} :=
    LR@{i j k} rec0@{i j}.

  Definition LRbuild0@{i j k} {Γ A B tmeq} :
    LogRel0@{i j k} Γ A B tmeq -> [ LogRel0@{i j k} | Γ ||- A ≅ B ] :=
    fun H => {|
      LRAd.pack := {| LRPack.eqTm := tmeq |} ;
      LRAd.adequate := H |}.

  Definition LogRelRec@{i j k} (l : TypeLevel) : forall l', l' << l ->
    list term -> term -> term -> (term -> term -> Type@{j}) -> Type@{k} :=
    match l with
      | zero => rec0@{j k}
      | one => fun _ _ => LogRel0@{i j k}
    end.

  Arguments LogRelRec l l' l_ /.

  Definition rec1 :=
    LogRelRec one.

  Definition LogRel1@{i j k l} :=
    LR@{j k l} rec1@{i j k}.

  Definition LogRel@{i j k l} (l : TypeLevel) :=
    LR@{j k l} (LogRelRec@{i j k} l).

  Definition LRbuild@{i j k l} {Γ l A B tmeq} :
    LR@{j k l} (LogRelRec@{i j k} l) Γ A B tmeq -> [ LogRel l | Γ ||- A ≅ B] :=
    fun H => {|
      LRAd.pack := {| LRPack.eqTm := tmeq |} ;
      LRAd.adequate := H |}.

  Definition LRU_@{i j k l} {l Γ A B} (H : URedTy (term := term) (U := U) l Γ A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B ] :=
    LRbuild (LRU (LogRelRec l) H).

  Definition LRne_@{i j k l} l {Γ A B} (neA : neRedTy (term := term) (U := U) Γ A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B ] :=
    LRbuild (LRne (LogRelRec l) neA).

  Definition LRPi_@{i j k l} l {Γ A B}
    (ΠA : PiRedTyPack@{k} (term := term) (Prod := Prod) Γ A B)
    (ΠAad : PiRedTyAdequate (term := term) (Prod := Prod) (LR (LogRelRec@{i j k} l)) ΠA)
    : [ LogRel@{i j k l} l | Γ ||- A  ≅ B] :=
    LRbuild (LRPi (LogRelRec l) ΠA ΠAad).

  Definition LRNat_@{i j k l} l {Γ A B}
    (NA : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRNat (LogRelRec l) NA).

  Definition LREmpty_@{i j k l} l {Γ A B}
    (NA : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LREmpty (LogRelRec l) NA).

  Definition LRId_@{i j k l} l {Γ A B}
    (IA : IdRedTyPack.IdRedTyPack@{k} (term := term) (Id := Id) Γ A B)
    (IAad : IdRedTyPack.IdRedTyAdequate (term := term) (Id := Id) (LR (LogRelRec@{i j k} l)) IA)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRId (LogRelRec l) IA IAad).

End MoreDefs.

(** To be explicit with universe levels use the rhs, e.g
   [ LogRel@{i j k l} l | Γ ||- A] or [ LogRel0@{i j k} ||- Γ ||- A ≅ B | RA ]
 *)
Notation "[ Γ ||-< l > A ≅ B ]" := [ LogRel l | Γ ||- A ≅ B].
Notation "[ Γ ||-< l > A ]" := [ LogRel l | Γ ||- A ≅ A].
Notation "[ Γ ||-< l > t : A | RA ]" := [ LogRel l | Γ ||- t ≅ t : A | RA ].
Notation "[ Γ ||-< l > t ≅ u : A | RA ]" := [ LogRel l | Γ ||- t ≅ u : A | RA ].
