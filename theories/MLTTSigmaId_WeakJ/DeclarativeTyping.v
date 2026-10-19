(** The declarative judgments of D2-W: well-formed contexts and types,
    typing, and typed conversion of types and of terms, with β and η for
    functions and pairs and the computation rules of the eliminators of
    natural numbers and Σ types. J has no computation rule: the term
    [tIdElimComp A x P hr] proves it propositionally, at type
    [tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr].

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/DeclarativeTyping.v at commit 9ca549d. The rules are laid out
    with several premises to a line, so that the five mutual judgments fit
    in one file; the rest of that file is in
    MLTTSigmaId_WeakJ.DeclarativeInstances and
    MLTTSigmaId_WeakJ.DeclarativeInduction. J's computation rule is removed,
    and the rules of tIdElimComp are written here.

    System: MLTTSigmaId_WeakJ. Layer: specification.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.

Set Primitive Projections.

(** Definitions in this file should be understood as the _specification_ of conversion
or typing, done in a declarative fashion. For instance, we _demand_ that conversion
be transitive by adding a corresponding rule. *)

(** ** Definitions *)
Section Definitions.

  (* We locally disable typing notations to be able to use them in the definition
  here before declaring the instance to which abstract notations are bound. *)
  Close Scope typing_scope.

  (** Typing and conversion are mutually defined inductive relations. To avoid having
  to bother with elimination of propositions, we put them in the Type sort. *)

  (** **** Context well-formation *)
  Inductive WfContextDecl : context -> Type :=
      | connil : [ |- ε ]
      | concons {Γ A} : [ |- Γ ] -> [ Γ |- A ] -> [ |- Γ ,, A]
  (** **** Type well-formation *)
  with WfTypeDecl : context -> term -> Type :=
      | wfTypeU {Γ} : [ |- Γ ] -> [ Γ |- U ]
      | wfTypeProd {Γ} {A B} : [ Γ |- A ] -> [Γ ,, A |- B ] ->
          [ Γ |- tProd A B ]
      | wfTypeNat {Γ} : [|- Γ] -> [Γ |- tNat]
      | wfTypeEmpty {Γ} : [|- Γ] -> [Γ |- tEmpty]
      | wfTypeSig {Γ} {A B} : [ Γ |- A ] -> [Γ ,, A |- B ] ->
          [ Γ |- tSig A B ]
      | wftTypeId {Γ} {A x y} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
          [Γ |- tId A x y]
      | wfTypeUniv {Γ} {A} : [ Γ |- A : U ] -> [ Γ |- A ]
  (** **** Typing *)
  with TypingDecl : context -> term -> term -> Type :=
      | wfVar {Γ} {n decl} : [   |- Γ ] -> in_ctx Γ n decl ->
          [ Γ |- tRel n : decl ]
      | wfTermProd {Γ} {A B} : [ Γ |- A : U] -> [Γ ,, A |- B : U ] ->
          [ Γ |- tProd A B : U ]
      | wfTermLam {Γ} {A B t} : [ Γ |- A ] -> [ Γ ,, A |- t : B ] ->
          [ Γ |- tLambda A t : tProd A B]
      | wfTermApp {Γ} {f a A B} : [ Γ |- f : tProd A B ] -> [ Γ |- a : A ] ->
          [ Γ |- tApp f a : B[a..] ]
      | wfTermNat {Γ} : [|-Γ] -> [Γ |- tNat : U]
      | wfTermZero {Γ} : [|-Γ] -> [Γ |- tZero : tNat]
      | wfTermSucc {Γ n} : [Γ |- n : tNat] -> [Γ |- tSucc n : tNat]
      | wfTermNatElim {Γ P hz hs n} : [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
          [Γ |- n : tNat] -> [Γ |- tNatElim P hz hs n : P[n..]]
      | wfTermEmpty {Γ} : [|-Γ] -> [Γ |- tEmpty : U]
      | wfTermEmptyElim {Γ P e} : [Γ ,, tEmpty |- P ] -> [Γ |- e : tEmpty] ->
          [Γ |- tEmptyElim P e : P[e..]]
      | wfTermSig {Γ} {A B} : [ Γ |- A : U] -> [Γ ,, A |- B : U ] ->
          [ Γ |- tSig A B : U ]
      | wfTermPair {Γ} {A B a b} : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- a : A] ->
          [Γ |- b : B[a..]] -> [Γ |- tPair A B a b : tSig A B]
      | wfTermFst {Γ A B p} : [Γ |- p : tSig A B] -> [Γ |- tFst p : A]
      | wfTermSnd {Γ A B p} : [Γ |- p : tSig A B] ->
          [Γ |- tSnd p : B[(tFst p)..]]
      | wfTermId {Γ} {A x y} : [Γ |- A : U] -> [Γ |- x : A] -> [Γ |- y : A] ->
          [Γ |- tId A x y : U]
      | wfTermRefl {Γ A x} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ |- tRefl A x : tId A x x]
      | wfTermIdElim {Γ A x P hr y e} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] ->
          [Γ |- e : tId A x y] -> [Γ |- tIdElim A x P hr y e : P[e .: y..]]
      | wfTermIdElimComp {Γ A x P hr} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[tRefl A x .: x..]] ->
          [Γ |- tIdElimComp A x P hr :
            tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr]
      | wfTermConv {Γ} {t A B} : [ Γ |- t : A ] -> [ Γ |- A ≅ B ] ->
          [ Γ |- t : B ]
  (** **** Conversion of types *)
  with ConvTypeDecl : context -> term -> term -> Type :=
      | TypePiCong {Γ} {A B C D} : [ Γ |- A] -> [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] -> [ Γ |- tProd A C ≅ tProd B D]
      | TypeSigCong {Γ} {A B C D} : [ Γ |- A] -> [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] -> [ Γ |- tSig A C ≅ tSig B D]
      | TypeIdCong {Γ A A' x x' y y'} : (* [Γ |- A] -> ?  *)
          [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] -> [Γ |- y ≅ y' : A] ->
          [Γ |- tId A x y ≅ tId A' x' y' ]
      | TypeRefl {Γ} {A} : [ Γ |- A ] -> [ Γ |- A ≅ A]
      | convUniv {Γ} {A B} : [ Γ |- A ≅ B : U ] -> [ Γ |- A ≅ B ]
      | TypeSym {Γ} {A B} : [ Γ |- A ≅ B ] -> [ Γ |- B ≅ A ]
      | TypeTrans {Γ} {A B C} : [ Γ |- A ≅ B] -> [ Γ |- B ≅ C] ->
          [ Γ |- A ≅ C]
  (** **** Conversion of terms *)
  with ConvTermDecl : context -> term -> term -> term -> Type :=
      | TermBRed {Γ} {a t A B} : [ Γ |- A ] -> [ Γ ,, A |- t : B ] ->
          [ Γ |- a : A ] -> [ Γ |- tApp (tLambda A t) a ≅ t[a..] : B[a..] ]
      | TermPiCong {Γ} {A B C D} : [ Γ |- A : U] -> [ Γ |- A ≅ B : U ] ->
          [ Γ ,, A |- C ≅ D : U ] -> [ Γ |- tProd A C ≅ tProd B D : U ]
      | TermAppCong {Γ} {a b f g A B} : [ Γ |- f ≅ g : tProd A B ] ->
          [ Γ |- a ≅ b : A ] -> [ Γ |- tApp f a ≅ tApp g b : B[a..] ]
      | TermLambdaCong {Γ} {t u A A' A'' B} : [ Γ |- A ] -> [ Γ |- A ≅ A' ] ->
          [ Γ |- A ≅ A'' ] -> [ Γ,, A |- t ≅ u : B ] ->
          [ Γ |- tLambda A' t ≅ tLambda A'' u : tProd A B ]
      | TermFunEta {Γ} {f A B} : [ Γ |- f : tProd A B ] ->
          [ Γ |- tLambda A (eta_expand f) ≅ f : tProd A B ]
      | TermSuccCong {Γ} {n n'} : [Γ |- n ≅ n' : tNat] ->
          [Γ |- tSucc n ≅ tSucc n' : tNat]
      | TermNatElimCong {Γ P P' hz hz' hs hs' n n'} : [Γ ,, tNat |- P ≅ P'] ->
          [Γ |- hz ≅ hz' : P[tZero..]] -> [Γ |- hs ≅ hs' : elimSuccHypTy P] ->
          [Γ |- n ≅ n' : tNat] ->
          [Γ |- tNatElim P hz hs n ≅ tNatElim P' hz' hs' n' : P[n..]]
      | TermNatElimZero {Γ P hz hs} : [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
          [Γ |- tNatElim P hz hs tZero ≅ hz : P[tZero..]]
      | TermNatElimSucc {Γ P hz hs n} : [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
          [Γ |- n : tNat] ->
          [Γ |- tNatElim P hz hs (tSucc n) ≅
            tApp (tApp hs n) (tNatElim P hz hs n) : P[(tSucc n)..]]
      | TermEmptyElimCong {Γ P P' e e'} : [Γ ,, tEmpty |- P ≅ P'] ->
          [Γ |- e ≅ e' : tEmpty] ->
          [Γ |- tEmptyElim P e ≅ tEmptyElim P' e' : P[e..]]
      | TermSigCong {Γ} {A A' B B'} : [ Γ |- A : U] -> [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] -> [ Γ |- tSig A B ≅ tSig A' B' : U ]
      | TermPairCong {Γ A A' A'' B B' B'' a a' b b'} : [Γ |- A] ->
          [Γ |- A ≅ A'] -> [Γ |- A ≅ A''] -> [Γ,, A |- B ≅ B'] ->
          [Γ,, A |- B ≅ B''] -> [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] ->
          [Γ |- tPair A' B' a b ≅ tPair A'' B'' a' b' : tSig A B]
      | TermPairEta {Γ} {A B p} : [Γ |- p : tSig A B] ->
          [Γ |- tPair A B (tFst p) (tSnd p) ≅ p : tSig A B]
      | TermFstCong {Γ A B p p'} : [Γ |- p ≅ p' : tSig A B] ->
          [Γ |- tFst p ≅ tFst p' : A]
      | TermFstBeta {Γ A B a b} : [Γ |- A] -> [Γ ,, A |- B] -> [Γ |- a : A] ->
          [Γ |- b : B[a..]] -> [Γ |- tFst (tPair A B a b) ≅ a : A]
      | TermSndCong {Γ A B p p'} : [Γ |- p ≅ p' : tSig A B] ->
          [Γ |- tSnd p ≅ tSnd p' : B[(tFst p)..]]
      | TermSndBeta {Γ A B a b} : [Γ |- A] -> [Γ ,, A |- B] -> [Γ |- a : A] ->
          [Γ |- b : B[a..]] ->
          [Γ |- tSnd (tPair A B a b) ≅ b : B[(tFst (tPair A B a b))..]]
      | TermIdCong {Γ A A' x x' y y'} : (* [Γ |- A] -> ?  *)
          [Γ |- A ≅ A' : U] -> [Γ |- x ≅ x' : A] -> [Γ |- y ≅ y' : A] ->
          [Γ |- tId A x y ≅ tId A' x' y' : U ]
      | TermReflCong {Γ A A' x x'} : [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
          [Γ |- tRefl A x ≅ tRefl A' x' : tId A x x]
      | TermIdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
          (* Parameters well formed: required for stability by weakening,
            in order to show that the context
            Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)
            remains well-formed under weakenings *)
          [Γ |- A] -> [Γ |- x : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
          [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] -> [Γ |- y ≅ y' : A] ->
          [Γ |- e ≅ e' : tId A x y] ->
          [Γ |- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]]
      | TermIdElimComp {Γ A A' x x' P P' hr hr'} :
          [Γ |- A] -> [Γ |- x : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
          [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
          [Γ |- tIdElimComp A x P hr ≅ tIdElimComp A' x' P' hr' :
            tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr]
      | TermRefl {Γ} {t A} : [ Γ |- t : A ] -> [ Γ |- t ≅ t : A ]
      | TermConv {Γ} {t t' A B} : [ Γ |- t ≅ t': A ] -> [ Γ |- A ≅ B ] ->
          [ Γ |- t ≅ t': B ]
      | TermSym {Γ} {t t' A} : [ Γ |- t ≅ t' : A ] -> [ Γ |- t' ≅ t : A ]
      | TermTrans {Γ} {t t' t'' A} : [ Γ |- t ≅ t' : A ] ->
          [ Γ |- t' ≅ t'' : A ] -> [ Γ |- t ≅ t'' : A ]

  where "[   |- Γ ]" := (WfContextDecl Γ)
  and   "[ Γ |- T ]" := (WfTypeDecl Γ T)
  and   "[ Γ |- t : T ]" := (TypingDecl Γ T t)
  and   "[ Γ |- A ≅ B ]" := (ConvTypeDecl Γ A B)
  and   "[ Γ |- t ≅ t' : T ]" := (ConvTermDecl Γ T t t').

End Definitions.
