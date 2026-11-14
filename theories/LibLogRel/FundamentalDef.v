(** The statements of the fundamental lemma for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    records that bundle the validity of a context, type, term,
    conversion or substitution with the validity of its boundaries.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d, its section Definitions.
    Moved here from the copies of Fundamental/Definitions.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the term formers found by instance resolution, as in
    LibLogRel.ValidityDef.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelUniverse ValidityDef.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

(** ** Definitions *)

(** These records bundle together all the validity data: they do not only say that the
relevant relation holds, but also that all its boundaries hold as well. For instance,
FundTm tells that not only the term is valid at a given type, but also that this type is
itself valid, and that the context is as well. This is needed because the definition of
later validity relations depends on earlier ones, and makes using the fundamental lemma
easier, because we can simply invoke it to get all the validity properties we need. *)

Section FundCon.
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

  Definition FundCon (Γ : list term) : Type := [||-v Γ ].
End FundCon.

Module FundTy.
Section FundTy.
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

  Record FundTy (Γ : list term) (A : term) : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ]
  }.
End FundTy.
End FundTy.

Export FundTy(FundTy,Build_FundTy).

Module FundTyEq.
Section FundTyEq.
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

  Record FundTyEq (Γ : list term) (A B : term) : Type := {
    VΓ : [||-v Γ ];
    VAB : [ Γ ||-v< one > A ≅ B | VΓ ]
  }.
End FundTyEq.
End FundTyEq.

Export FundTyEq(FundTyEq,Build_FundTyEq).

Module FundTm.
Section FundTm.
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

  Record FundTm (Γ : list term) (A t : term) : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ];
    Vt : [ Γ ||-v< one > t : A | VΓ | VA ];
  }.
End FundTm.
End FundTm.

Export FundTm(FundTm,Build_FundTm).

Module FundTmEq.
Section FundTmEq.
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

  Record FundTmEq (Γ : list term) (A t u : term) : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ];
    Vtu : [ Γ ||-v< one > t ≅ u : A | VΓ | VA ];
  }.
End FundTmEq.
End FundTmEq.

Export FundTmEq(FundTmEq,Build_FundTmEq).

Module FundSubst.
Section FundSubst.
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

  Record FundSubst (Γ Δ : list term) (wfΓ : [|- Γ]) (σ : nat -> term) : Type := {
    VΔ : [||-v Δ ] ;
    Vσ : [VΔ | Γ ||-v σ : Δ | wfΓ] ;
  }.
End FundSubst.
End FundSubst.

Export FundSubst(FundSubst,Build_FundSubst).

Module FundSubstConv.
Section FundSubstConv.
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

  Record FundSubstConv (Γ Δ : list term) (wfΓ : [|- Γ]) (σ σ' : nat -> term) : Type := {
    VΔ : [||-v Δ ] ;
    Veq : [VΔ | Γ ||-v σ ≅ σ' : Δ | wfΓ ] ;
  }.
End FundSubstConv.
End FundSubstConv.

Export FundSubstConv(FundSubstConv,Build_FundSubstConv).
