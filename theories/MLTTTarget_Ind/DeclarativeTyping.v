(** The declarative judgments of D5-Ind: D5's (MLTTTarget/
    DeclarativeTyping.v, whose header lists them) over a signature of
    inductive families, with the typing and the conversion of a list of
    terms against a telescope, and seven rules of the families: a
    family's formation, its constructors, its eliminator and ι, the
    four of Families/Rules.v's FamilyRules, and the congruences of the
    former, the constructors and the eliminator, the three of
    Families/Congruence.v's FamilyCongruence. The signature is the class
    of Notations.v, taken from the context.

    Source: Adapted from D5's DeclarativeTyping.v, itself adapted from
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), file theories/DeclarativeTyping.v at
    commit 9ca549d. The telescope judgments and the families' rules are
    written here, after the typing of variant (A) of the experiment
    "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its Typing.v: tys and eqs
    mutual with the judgments), stated as Families/Rules.v's and
    Families/Congruence.v's classes state them.

    System: MLTTTarget_Ind. Layer: specification.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import FamilyInstances.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget.Families Require Import Schema.

Set Primitive Projections.

(** Definitions in this file should be understood as the _specification_ of conversion
or typing, done in a declarative fashion. For instance, we _demand_ that conversion
be transitive by adding a corresponding rule. *)

(** ** Definitions *)
Section Definitions.
  Context {Σ : Signature}.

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
      | wfTypeU {Γ l} : [ |- Γ ] -> [ Γ |- U l ]
      | wfTypeProd {Γ} {A B} : [ Γ |- A ] -> [Γ ,, A |- B ] ->
          [ Γ |- tProd A B ]
      | wfTypeNat {Γ} : [|- Γ] -> [Γ |- tNat]
      | wfTypeEmpty {Γ} : [|- Γ] -> [Γ |- tEmpty]
      | wfTypeSig {Γ} {A B} : [ Γ |- A ] -> [Γ ,, A |- B ] ->
          [ Γ |- tSig A B ]
      | wftTypeId {Γ} {A x y} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
          [Γ |- tId A x y]
      | wfTypeUnit {Γ} : [|- Γ] -> [Γ |- tUnit]
      | wfTypeBool {Γ} : [|- Γ] -> [Γ |- tBool]
      | wfTypeSum {Γ} {A B} : [Γ |- A] -> [Γ |- B] -> [Γ |- tSum A B]
      | wfTypeEl {Γ} {l a} : [ Γ |- a : U l ] -> [ Γ |- tEl a ]
  (** **** Typing *)
      | wfTypeInd {Γ d D ps ixs} : nth_error Σ d = Some D -> [|- Γ] ->
          TeleTypingDecl Γ nil ps (d_pars D) ->
          TeleTypingDecl Γ nil ixs (inst_tele ps (d_idx D)) ->
          [Γ |- tInd d ps ixs]
  with TypingDecl : context -> term -> term -> Type :=
      | wfVar {Γ} {n decl} : [   |- Γ ] -> in_ctx Γ n decl ->
          [ Γ |- tRel n : decl ]
      | wfTermLam {Γ} {A B t} : [ Γ |- A ] -> [ Γ ,, A |- t : B ] ->
          [ Γ |- tLambda A t : tProd A B]
      | wfTermApp {Γ} {f a A B} : [ Γ |- f : tProd A B ] -> [ Γ |- a : A ] ->
          [ Γ |- tApp f a : B[a..] ]
      | wfTermZero {Γ} : [|-Γ] -> [Γ |- tZero : tNat]
      | wfTermSucc {Γ n} : [Γ |- n : tNat] -> [Γ |- tSucc n : tNat]
      | wfTermNatElim {Γ P hz hs n} : [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
          [Γ |- n : tNat] -> [Γ |- tNatElim P hz hs n : P[n..]]
      | wfTermEmptyElim {Γ P e} : [Γ ,, tEmpty |- P ] -> [Γ |- e : tEmpty] ->
          [Γ |- tEmptyElim P e : P[e..]]
      | wfTermPair {Γ} {A B a b} : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- a : A] ->
          [Γ |- b : B[a..]] -> [Γ |- tPair A B a b : tSig A B]
      | wfTermFst {Γ A B p} : [Γ |- p : tSig A B] -> [Γ |- tFst p : A]
      | wfTermSnd {Γ A B p} : [Γ |- p : tSig A B] ->
          [Γ |- tSnd p : B[(tFst p)..]]
      | wfTermRefl {Γ A x} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ |- tRefl A x : tId A x x]
      | wfTermIdElim {Γ A x P hr y e} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] ->
          [Γ |- e : tId A x y] -> [Γ |- tIdElim A x P hr y e : P[e .: y..]]
      | wfTermTt {Γ} : [|- Γ] -> [Γ |- tTt : tUnit]
      | wfTermTrue {Γ} : [|- Γ] -> [Γ |- tTrue : tBool]
      | wfTermFalse {Γ} : [|- Γ] -> [Γ |- tFalse : tBool]
      | wfTermBoolElim {Γ P ht hf b} : [Γ ,, tBool |- P] ->
          [Γ |- ht : P[tTrue..]] -> [Γ |- hf : P[tFalse..]] ->
          [Γ |- b : tBool] -> [Γ |- tBoolElim P ht hf b : P[b..]]
      | wfTermInl {Γ A B a} : [Γ |- A] -> [Γ |- B] -> [Γ |- a : A] ->
          [Γ |- tInl A B a : tSum A B]
      | wfTermInr {Γ A B b} : [Γ |- A] -> [Γ |- B] -> [Γ |- b : B] ->
          [Γ |- tInr A B b : tSum A B]
      | wfTermSumElim {Γ A B P hl hr s} : [Γ |- A] -> [Γ |- B] ->
          [Γ ,, tSum A B |- P] ->
          [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ |- s : tSum A B] -> [Γ |- tSumElim A B P hl hr s : P[s..]]
      | wfTermcU {Γ l j} : [|- Γ] -> j < l -> [Γ |- cU l j : U l]
      | wfTermcNat {Γ l} : [|- Γ] -> [Γ |- cNat l : U l]
      | wfTermcEmpty {Γ l} : [|- Γ] -> [Γ |- cEmpty l : U l]
      | wfTermcProd {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- cProd a b : U l]
      | wfTermcSig {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- cSig a b : U l]
      | wfTermcId {Γ l a x y} : [Γ |- a : U l] -> [Γ |- x : tEl a] ->
          [Γ |- y : tEl a] -> [Γ |- cId a x y : U l]
      | wfTermcUnit {Γ l} : [|- Γ] -> [Γ |- cUnit l : U l]
      | wfTermcBool {Γ l} : [|- Γ] -> [Γ |- cBool l : U l]
      | wfTermcSum {Γ l a b} : [Γ |- a : U l] -> [Γ |- b : U l] ->
          [Γ |- cSum a b : U l]
      | wfTermcLift {Γ l a} : [Γ |- a : U l] -> [Γ |- cLift a : U (S l)]
      | wfTermConv {Γ} {t A B} : [ Γ |- t : A ] -> [ Γ |- A ≅ B ] ->
          [ Γ |- t : B ]
  (** **** Conversion of types *)
      | wfTermCon {Γ d D k c ps xs} : nth_error Σ d = Some D ->
          nth_error (d_ctors D) k = Some c -> [|- Γ] ->
          TeleTypingDecl Γ nil ps (d_pars D) ->
          TeleTypingDecl Γ nil xs (inst_tele ps (arg_tele d D c)) ->
          [Γ |- tCon d k ps xs : tInd d ps (con_ret c ps xs)]
      | wfTermElim {Γ d D l ps P bs ixs t} : nth_error Σ d = Some D ->
          TeleTypingDecl Γ nil ps (d_pars D) ->
          [Γ |- P : motive_ty d D ps l] -> length bs = length (d_ctors D) ->
          (forall k c, nth_error (d_ctors D) k = Some c ->
             [Γ |- nth k bs fam_dflt : branch_ty d D ps P k c]) ->
          TeleTypingDecl Γ nil ixs (inst_tele ps (d_idx D)) ->
          [Γ |- t : tInd d ps ixs] ->
          [Γ |- tElim d ps P bs ixs t : motive_at P ixs t]
  with ConvTypeDecl : context -> term -> term -> Type :=
      | TypePiCong {Γ} {A B C D} : [ Γ |- A] -> [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] -> [ Γ |- tProd A C ≅ tProd B D]
      | TypeSigCong {Γ} {A B C D} : [ Γ |- A] -> [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] -> [ Γ |- tSig A C ≅ tSig B D]
      | TypeIdCong {Γ A A' x x' y y'} : (* [Γ |- A] -> ?  *)
          [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] -> [Γ |- y ≅ y' : A] ->
          [Γ |- tId A x y ≅ tId A' x' y' ]
      | TypeSumCong {Γ A A' B B'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ |- tSum A B ≅ tSum A' B']
      | TypeRefl {Γ} {A} : [ Γ |- A ] -> [ Γ |- A ≅ A]
      | TypeElCong {Γ l a a'} : [ Γ |- a ≅ a' : U l ] -> [ Γ |- tEl a ≅ tEl a' ]
      | TypeElU {Γ l j} : [|- Γ] -> j < l -> [Γ |- tEl (cU l j) ≅ U j]
      | TypeElNat {Γ l} : [|- Γ] -> [Γ |- tEl (cNat l) ≅ tNat]
      | TypeElEmpty {Γ l} : [|- Γ] -> [Γ |- tEl (cEmpty l) ≅ tEmpty]
      | TypeElProd {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- tEl (cProd a b) ≅ tProd (tEl a) (tEl b)]
      | TypeElSig {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- tEl (cSig a b) ≅ tSig (tEl a) (tEl b)]
      | TypeElId {Γ l a x y} : [Γ |- a : U l] -> [Γ |- x : tEl a] ->
          [Γ |- y : tEl a] -> [Γ |- tEl (cId a x y) ≅ tId (tEl a) x y]
      | TypeElUnit {Γ l} : [|- Γ] -> [Γ |- tEl (cUnit l) ≅ tUnit]
      | TypeElBool {Γ l} : [|- Γ] -> [Γ |- tEl (cBool l) ≅ tBool]
      | TypeElSum {Γ l a b} : [Γ |- a : U l] -> [Γ |- b : U l] ->
          [Γ |- tEl (cSum a b) ≅ tSum (tEl a) (tEl b)]
      | TypeElLift {Γ l a} : [Γ |- a : U l] -> [Γ |- tEl (cLift a) ≅ tEl a]
      | TypeSym {Γ} {A B} : [ Γ |- A ≅ B ] -> [ Γ |- B ≅ A ]
      | TypeTrans {Γ} {A B C} : [ Γ |- A ≅ B] -> [ Γ |- B ≅ C] ->
          [ Γ |- A ≅ C]
  (** **** Conversion of terms *)
      | TypeIndCong {Γ d D ps ps' ixs ixs'} : nth_error Σ d = Some D -> [|- Γ] ->
          TeleConvDecl Γ nil ps ps' (d_pars D) ->
          TeleConvDecl Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
          [Γ |- tInd d ps ixs ≅ tInd d ps' ixs']
  with ConvTermDecl : context -> term -> term -> term -> Type :=
      | TermBRed {Γ} {a t A B} : [ Γ |- A ] -> [ Γ ,, A |- t : B ] ->
          [ Γ |- a : A ] -> [ Γ |- tApp (tLambda A t) a ≅ t[a..] : B[a..] ]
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
      | TermIdElimRefl {Γ A x P hr y A' z} : [Γ |- A] -> [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] -> [Γ |- A'] ->
          [Γ |- z : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ y : A] ->
          [Γ |- x ≅ z : A] ->
          [Γ |- tIdElim A x P hr y (tRefl A' z) ≅ hr : P[tRefl A' z .: y..]]
      | TermUnitEta {Γ t t'} : [Γ |- t : tUnit] -> [Γ |- t' : tUnit] ->
          [Γ |- t ≅ t' : tUnit]
      | TermBoolElimCong {Γ P P' ht ht' hf hf' b b'} :
          [Γ ,, tBool |- P ≅ P'] -> [Γ |- ht ≅ ht' : P[tTrue..]] ->
          [Γ |- hf ≅ hf' : P[tFalse..]] -> [Γ |- b ≅ b' : tBool] ->
          [Γ |- tBoolElim P ht hf b ≅ tBoolElim P' ht' hf' b' : P[b..]]
      | TermBoolElimTrue {Γ P ht hf} : [Γ ,, tBool |- P] ->
          [Γ |- ht : P[tTrue..]] -> [Γ |- hf : P[tFalse..]] ->
          [Γ |- tBoolElim P ht hf tTrue ≅ ht : P[tTrue..]]
      | TermBoolElimFalse {Γ P ht hf} : [Γ ,, tBool |- P] ->
          [Γ |- ht : P[tTrue..]] -> [Γ |- hf : P[tFalse..]] ->
          [Γ |- tBoolElim P ht hf tFalse ≅ hf : P[tFalse..]]
      | TermInlCong {Γ A A' B B' a a'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ |- a ≅ a' : A] -> [Γ |- tInl A B a ≅ tInl A' B' a' : tSum A B]
      | TermInrCong {Γ A A' B B' b b'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ |- b ≅ b' : B] -> [Γ |- tInr A B b ≅ tInr A' B' b' : tSum A B]
      | TermSumElimCong {Γ A A' B B' P P' hl hl' hr hr' s s'} :
          [Γ |- A] -> [Γ |- B] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ ,, tSum A B |- P ≅ P'] ->
          [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ |- s ≅ s' : tSum A B] ->
          [Γ |- tSumElim A B P hl hr s ≅ tSumElim A' B' P' hl' hr' s' : P[s..]]
      | TermSumElimInl {Γ A B P hl hr A' B' a} : [Γ |- A] -> [Γ |- B] ->
          [Γ ,, tSum A B |- P] ->
          [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ |- A'] -> [Γ |- B'] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ |- a : A] ->
          [Γ |- tSumElim A B P hl hr (tInl A' B' a) ≅ hl[a..] :
            P[(tInl A' B' a)..]]
      | TermSumElimInr {Γ A B P hl hr A' B' b} : [Γ |- A] -> [Γ |- B] ->
          [Γ ,, tSum A B |- P] ->
          [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
          [Γ |- A'] -> [Γ |- B'] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
          [Γ |- b : B] ->
          [Γ |- tSumElim A B P hl hr (tInr A' B' b) ≅ hr[b..] :
            P[(tInr A' B' b)..]]
      | TermcProdCong {Γ l a a' b b'} : [Γ |- a : U l] -> [Γ |- a ≅ a' : U l] ->
          [Γ ,, tEl a |- b ≅ b' : U l] -> [Γ |- cProd a b ≅ cProd a' b' : U l]
      | TermcSigCong {Γ l a a' b b'} : [Γ |- a : U l] -> [Γ |- a ≅ a' : U l] ->
          [Γ ,, tEl a |- b ≅ b' : U l] -> [Γ |- cSig a b ≅ cSig a' b' : U l]
      | TermcIdCong {Γ l a a' x x' y y'} : [Γ |- a ≅ a' : U l] ->
          [Γ |- x ≅ x' : tEl a] -> [Γ |- y ≅ y' : tEl a] ->
          [Γ |- cId a x y ≅ cId a' x' y' : U l]
      | TermcSumCong {Γ l a a' b b'} : [Γ |- a ≅ a' : U l] ->
          [Γ |- b ≅ b' : U l] -> [Γ |- cSum a b ≅ cSum a' b' : U l]
      | TermcLiftCong {Γ l a a'} : [Γ |- a ≅ a' : U l] ->
          [Γ |- cLift a ≅ cLift a' : U (S l)]
      | TermcLiftU {Γ l j} : [|- Γ] -> j < l ->
          [Γ |- cLift (cU l j) ≅ cU (S l) j : U (S l)]
      | TermcLiftNat {Γ l} : [|- Γ] ->
          [Γ |- cLift (cNat l) ≅ cNat (S l) : U (S l)]
      | TermcLiftEmpty {Γ l} : [|- Γ] ->
          [Γ |- cLift (cEmpty l) ≅ cEmpty (S l) : U (S l)]
      | TermcLiftProd {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- cLift (cProd a b) ≅ cProd (cLift a) (cLift b) : U (S l)]
      | TermcLiftSig {Γ l a b} : [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
          [Γ |- cLift (cSig a b) ≅ cSig (cLift a) (cLift b) : U (S l)]
      | TermcLiftId {Γ l a x y} : [Γ |- a : U l] -> [Γ |- x : tEl a] ->
          [Γ |- y : tEl a] ->
          [Γ |- cLift (cId a x y) ≅ cId (cLift a) x y : U (S l)]
      | TermcLiftUnit {Γ l} : [|- Γ] ->
          [Γ |- cLift (cUnit l) ≅ cUnit (S l) : U (S l)]
      | TermcLiftBool {Γ l} : [|- Γ] ->
          [Γ |- cLift (cBool l) ≅ cBool (S l) : U (S l)]
      | TermcLiftSum {Γ l a b} : [Γ |- a : U l] -> [Γ |- b : U l] ->
          [Γ |- cLift (cSum a b) ≅ cSum (cLift a) (cLift b) : U (S l)]
      | TermRefl {Γ} {t A} : [ Γ |- t : A ] -> [ Γ |- t ≅ t : A ]
      | TermConv {Γ} {t t' A B} : [ Γ |- t ≅ t': A ] -> [ Γ |- A ≅ B ] ->
          [ Γ |- t ≅ t': B ]
      | TermSym {Γ} {t t' A} : [ Γ |- t ≅ t' : A ] -> [ Γ |- t' ≅ t : A ]
      | TermTrans {Γ} {t t' t'' A} : [ Γ |- t ≅ t' : A ] ->
          [ Γ |- t' ≅ t'' : A ] -> [ Γ |- t ≅ t'' : A ]

      | TermConCong {Γ d D k c ps ps' xs xs'} : nth_error Σ d = Some D ->
          nth_error (d_ctors D) k = Some c -> [|- Γ] ->
          TeleConvDecl Γ nil ps ps' (d_pars D) ->
          TeleConvDecl Γ nil xs xs' (inst_tele ps (arg_tele d D c)) ->
          [Γ |- tCon d k ps xs ≅ tCon d k ps' xs' : tInd d ps (con_ret c ps xs)]
      | TermElimCong {Γ d D l ps ps' P P' bs bs' ixs ixs' t t'} : nth_error Σ d = Some D ->
          TeleConvDecl Γ nil ps ps' (d_pars D) ->
          [Γ |- P ≅ P' : motive_ty d D ps l] ->
          length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
          (forall k c, nth_error (d_ctors D) k = Some c ->
             [Γ |- nth k bs fam_dflt ≅ nth k bs' fam_dflt : branch_ty d D ps P k c]) ->
          TeleConvDecl Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
          [Γ |- t ≅ t' : tInd d ps ixs] ->
          [Γ |- tElim d ps P bs ixs t ≅ tElim d ps' P' bs' ixs' t' : motive_at P ixs t]
      | TermElimIota {Γ d D l k c ps P bs xs} : nth_error Σ d = Some D ->
          nth_error (d_ctors D) k = Some c ->
          TeleTypingDecl Γ nil ps (d_pars D) ->
          [Γ |- P : motive_ty d D ps l] -> length bs = length (d_ctors D) ->
          (forall k c, nth_error (d_ctors D) k = Some c ->
             [Γ |- nth k bs fam_dflt : branch_ty d D ps P k c]) ->
          TeleTypingDecl Γ nil xs (inst_tele ps (arg_tele d D c)) ->
          [Γ |- tElim d ps P bs (con_ret c ps xs) (tCon d k ps xs) ≅ iota_rhs d ps P bs k c xs :
            motive_at P (con_ret c ps xs) (tCon d k ps xs)]

  (** **** Telescopes *)
  (** [TeleTypingDecl Γ pre ts D]: each term of [ts] has the type of its
      entry of [D], instantiated by [pre] and the terms of [ts] before
      it. *)
  with TeleTypingDecl : context -> list term -> list term -> list term -> Type :=
      | teleNil {Γ pre} : TeleTypingDecl Γ pre nil nil
      | teleCons {Γ pre t ts A D} : [Γ |- t : A[inst pre]] ->
          TeleTypingDecl Γ (pre ++ t :: nil) ts D ->
          TeleTypingDecl Γ pre (t :: ts) (A :: D)
  (** [TeleConvDecl Γ pre ts us D]: the terms of [ts] and [us] are
      convertible pairwise at the entries of [D], each instantiated by
      [pre] and the terms of [ts] before it. *)
  with TeleConvDecl : context -> list term -> list term -> list term -> list term -> Type :=
      | teleConvNil {Γ pre} : TeleConvDecl Γ pre nil nil nil
      | teleConvCons {Γ pre t t' ts ts' A D} : [Γ |- t ≅ t' : A[inst pre]] ->
          TeleConvDecl Γ (pre ++ t :: nil) ts ts' D ->
          TeleConvDecl Γ pre (t :: ts) (t' :: ts') (A :: D)

  where "[   |- Γ ]" := (WfContextDecl Γ)
  and   "[ Γ |- T ]" := (WfTypeDecl Γ T)
  and   "[ Γ |- t : T ]" := (TypingDecl Γ T t)
  and   "[ Γ |- A ≅ B ]" := (ConvTypeDecl Γ A B)
  and   "[ Γ |- t ≅ t' : T ]" := (ConvTermDecl Γ T t t').

End Definitions.

(** * Examples *)

(** A telescope of one entry, its two terms convertible. *)
Example tele_conv_one {Σ : Signature} Γ t t' A :
  ConvTermDecl Γ A[inst nil] t t' -> TeleConvDecl Γ nil (t :: nil) (t' :: nil) (A :: nil).
Proof. intros H; exact (teleConvCons H teleConvNil). Qed.

(** The natural numbers as the family 0, the signature's only one: a
    type in the empty context, and zero an element of it, with no
    parameters, no indices and no arguments. *)
Example nat_zero_typed :
  let Z : ctor term := {| c_args := nil; c_recs := nil; c_ret := nil |} in
  let N : decl term := {| d_pars := nil; d_idx := nil;
              d_ctors := cons Z (cons {| c_args := nil; c_recs := cons (Datatypes.pair None nil : recarg term) nil;
                                         c_ret := nil |} nil) |} in
  prod (WfTypeDecl (Σ := cons N nil) nil (tInd 0 nil nil))
    (TypingDecl (Σ := cons N nil) nil (tInd 0 nil nil) (tCon 0 0 nil nil)).
Proof.
  intros Z N; split.
  - exact (wfTypeInd (Σ := cons N nil) (d := 0) (D := N) eq_refl connil teleNil teleNil).
  - exact (wfTermCon (Σ := cons N nil) (d := 0) (k := 0) (D := N) (c := Z) eq_refl eq_refl connil teleNil teleNil).
Qed.
