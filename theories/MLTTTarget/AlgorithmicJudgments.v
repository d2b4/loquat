(** The algorithmic judgments of D5: typed algorithmic conversion of
    types, neutrals and terms, each with a variant for weak-head normal
    forms, and algorithmic well-formedness of contexts and types, type
    inference and type checking, over any conversion. Each universe
    U l is compared by its level; a decoding of a neutral code is a
    neutral type, compared by its code; codes are compared by their
    formers at their universe, and lifts of neutral codes as neutrals.
    Inference gives a code the universe of its level, and a lift the
    next one. Any two weak-head normal forms of the unit type are
    convertible, by η; injections and the eliminator of sums are
    compared without their annotations, as identity types are. The
    file is over 250 lines and stays whole, as one subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AlgorithmicJudgments.v at commit 9ca549d, its section
    Definitions, as adapted for D2 in MLTTSigmaId.AlgorithmicJudgments.
    Its untyped conversion is left out; the instances and induction
    principles are in MLTTTarget.AlgorithmicInstances. LogRel-Coq's
    universe is à la Russell; the rules of the universes, decodings,
    codes and lifts that replace its rules for types as terms are
    written here.

    The file is D3's MLTTUniverses.AlgorithmicJudgments, with the rules
    of unit, booleans, sums and their codes written here.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Definitions.

  (** We locally disable typing notations to be able to use them in the definition
  here before declaring the right instance. *)
  Close Scope typing_scope.

(** ** Typed conversion *)

  (** **** Conversion of types *)
  Inductive ConvTypeAlg : context -> term -> term  -> Type :=
    | typeConvRed {Γ A A' B B'} :
      [A ⤳* A'] ->
      [B ⤳* B'] ->
      [Γ |- A' ≅h B'] ->
      [Γ |- A ≅ B]
  (** **** Conversion of types reduced to weak-head normal forms *)
  with ConvTypeRedAlg : context -> term -> term -> Type :=
    | typePiCongAlg {Γ A B A' B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ ,, A |- B ≅ B'] ->
      [ Γ |- tProd A B ≅h tProd A' B']
    | typeUnivConvAlg {Γ l} :
      [Γ |- U l ≅h U l]
    | typeNatConvAlg {Γ} :
      [Γ |- tNat ≅h tNat]
    | typeEmptyConvAlg {Γ} :
      [Γ |- tEmpty ≅h tEmpty]
    | typeSigCongAlg {Γ A B A' B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ ,, A |- B ≅ B'] ->
      [ Γ |- tSig A B ≅h tSig A' B']
    | typeIdCongAlg {Γ A A' x x' y y'} :
      [ Γ |- A ≅ A'] ->
      [ Γ |- x ≅ x' : A] ->
      [ Γ |- y ≅ y' : A] ->
      [ Γ |- tId A x y ≅h tId A' x' y']
    | typeUnitConvAlg {Γ} :
      [Γ |- tUnit ≅h tUnit]
    | typeBoolConvAlg {Γ} :
      [Γ |- tBool ≅h tBool]
    | typeSumCongAlg {Γ A A' B B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ |- B ≅ B'] ->
      [ Γ |- tSum A B ≅h tSum A' B']
    | typeElNeuConvAlg {Γ m n T} :
      whne (tEl m) ->
      whne (tEl n) ->
      [ Γ |- m ~ n ▹ T] ->
      [ Γ |- tEl m ≅h tEl n]
  (** **** Conversion of neutral terms *)
  with ConvNeuAlg : context -> term -> term  -> term -> Type :=
    | neuVarConvAlg {Γ n decl} :
      in_ctx Γ n decl ->
      [Γ |- tRel n ~ tRel n ▹ decl]
    | neuAppCongAlg {Γ m n t u A B} :
      [ Γ |- m ~h n ▹ tProd A B ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- tApp m t ~ tApp n u ▹ B[t..] ]
    | neuNatElimCong {Γ n n' P P' hz hz' hs hs'} :
    (** Here, we know by invariant that the inferred type has to be tNat,
    so there should be no need to check that, but with parameterized/indexed
    inductive we need to recover informations from the neutrals to construct
    the context for the predicate and the type of the branches. *)
      [Γ |- n ~h n' ▹ tNat] ->
      [Γ,, tNat |- P ≅ P'] ->
      [Γ |- hz ≅ hz' : P[tZero..]] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy P] ->
      [Γ |- tNatElim P hz hs n ~ tNatElim P' hz' hs' n' ▹ P[n..]]
    | neuEmptyElimCong {Γ P P' e e'} :
      [Γ |- e ~h e' ▹ tEmpty] ->
      [Γ ,, tEmpty |- P ≅ P'] ->
      [Γ |- tEmptyElim P e ~ tEmptyElim P' e' ▹ P[e..]]
    | neuFstCongAlg {Γ m n A B} :
      [ Γ |- m ~h n ▹ tSig A B ] ->
      [ Γ |- tFst m ~ tFst n ▹ A ]
    | neuSndCongAlg {Γ m n A B} :
      [ Γ |- m ~h n ▹ tSig A B ] ->
      [ Γ |- tSnd m ~ tSnd n ▹ B[(tFst m)..] ]
    | neuIdElimCong {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
      [Γ |- e ~h e' ▹ tId A'' x'' y''] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' ▹ P[e .: y..] ]
    | neuBoolElimCong {Γ P P' ht ht' hf hf' b b'} :
      [Γ |- b ~h b' ▹ tBool] ->
      [Γ ,, tBool |- P ≅ P'] ->
      [Γ |- ht ≅ ht' : P[tTrue..]] ->
      [Γ |- hf ≅ hf' : P[tFalse..]] ->
      [Γ |- tBoolElim P ht hf b ~ tBoolElim P' ht' hf' b' ▹ P[b..]]
    (** As for identity types, the annotations are not compared: the
        inferred type of the neutrals and the typing of both sides
        make them convertible. *)
    | neuSumElimCong {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
      [Γ |- s ~h s' ▹ tSum A'' B''] ->
      [Γ ,, tSum A B |- P ≅ P'] ->
      [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- tSumElim A B P hl hr s ~ tSumElim A' B' P' hl' hr' s' ▹ P[s..]]
    | neuLiftCongAlg {Γ l n n'} :
      [Γ |- n ~h n' ▹ U l] ->
      [Γ |- cLift n ~ cLift n' ▹ U (S l)]
  (** **** Conversion of neutral terms at a type reduced to weak-head normal form*)
  with ConvNeuRedAlg : context -> term -> term -> term -> Type :=
    | neuConvRed {Γ m n A A'} :
      [Γ |- m ~ n ▹ A] ->
      [A ⤳* A'] ->
      whnf A' ->
      [Γ |- m ~h n ▹ A']
  (** **** Conversion of terms *)
  with ConvTermAlg : context -> term -> term -> term -> Type :=
    | termConvRed {Γ t t' u u' A A'} :
      [A ⤳* A'] ->
      [t ⤳* t'] ->
      [u ⤳* u' ] ->
      [Γ |- t' ≅h u' : A'] ->
      [Γ |- t ≅ u : A]
  (** **** Conversion of terms reduced to a weak-head normal form at a reduced type *)
  with ConvTermRedAlg : context -> term -> term -> term -> Type :=
    | termZeroReflAlg {Γ} :
      [Γ |- tZero ≅h tZero : tNat]
    | termSuccCongAlg {Γ t t'} :
      [Γ |- t ≅ t' : tNat] ->
      [Γ |- tSucc t ≅h tSucc t' : tNat]
    | termFunConvAlg {Γ : context} {f g A B} :
      whnf f ->
      whnf g ->
      [ Γ,, A |- eta_expand f ≅ eta_expand g : B] ->
      [ Γ |- f ≅h g : tProd A B]
    | termPairConvAlg {Γ : context} {p q A B} :
      whnf p ->
      whnf q ->
      [ Γ |- tFst p ≅ tFst q : A] ->
      [ Γ |- tSnd p ≅ tSnd q : B[(tFst p)..]] ->
      [ Γ |- p ≅h q : tSig A B]
    | termIdReflCong {Γ A A' A'' x x' y y'} :
      [Γ |- tRefl A x ≅h tRefl A' x' : tId A'' y y' ]
    (** Any two weak-head normal forms of the unit type are convertible,
        by η. *)
    | termUnitConvAlg {Γ t u} :
      whnf t ->
      whnf u ->
      [Γ |- t ≅h u : tUnit]
    | termTrueReflAlg {Γ} :
      [Γ |- tTrue ≅h tTrue : tBool]
    | termFalseReflAlg {Γ} :
      [Γ |- tFalse ≅h tFalse : tBool]
    (** Injections are compared by their arguments, at the summand of
        the reduced type; their annotations are not compared. *)
    | termInlCongAlg {Γ A A' A'' B B' B'' a a'} :
      [Γ |- a ≅ a' : A''] ->
      [Γ |- tInl A B a ≅h tInl A' B' a' : tSum A'' B'']
    | termInrCongAlg {Γ A A' A'' B B' B'' b b'} :
      [Γ |- b ≅ b' : B''] ->
      [Γ |- tInr A B b ≅h tInr A' B' b' : tSum A'' B'']
    | termcUReflAlg {Γ l j} :
      [Γ |- cU l j ≅h cU l j : U l]
    | termcNatReflAlg {Γ l} :
      [Γ |- cNat l ≅h cNat l : U l]
    | termcEmptyReflAlg {Γ l} :
      [Γ |- cEmpty l ≅h cEmpty l : U l]
    | termcProdCongAlg {Γ l a a' b b'} :
      [Γ |- a ≅ a' : U l] ->
      [Γ ,, tEl a |- b ≅ b' : U l] ->
      [Γ |- cProd a b ≅h cProd a' b' : U l]
    | termcSigCongAlg {Γ l a a' b b'} :
      [Γ |- a ≅ a' : U l] ->
      [Γ ,, tEl a |- b ≅ b' : U l] ->
      [Γ |- cSig a b ≅h cSig a' b' : U l]
    | termcIdCongAlg {Γ l a a' x x' y y'} :
      [Γ |- a ≅ a' : U l] ->
      [Γ |- x ≅ x' : tEl a] ->
      [Γ |- y ≅ y' : tEl a] ->
      [Γ |- cId a x y ≅h cId a' x' y' : U l]
    | termcUnitReflAlg {Γ l} :
      [Γ |- cUnit l ≅h cUnit l : U l]
    | termcBoolReflAlg {Γ l} :
      [Γ |- cBool l ≅h cBool l : U l]
    | termcSumCongAlg {Γ l a a' b b'} :
      [Γ |- a ≅ a' : U l] ->
      [Γ |- b ≅ b' : U l] ->
      [Γ |- cSum a b ≅h cSum a' b' : U l]
    | termNeuConvAlg {Γ m n T P} :
      [Γ |- m ~ n ▹ T] ->
      isPosType P ->
      [Γ |- m ≅h n : P]

  where "[ Γ |- A ≅ B ]" := (ConvTypeAlg Γ A B)
  and "[ Γ |- A ≅h B ]" := (ConvTypeRedAlg Γ A B)
  and "[ Γ |- m ~ n ▹ T ]" := (ConvNeuAlg Γ T m n)
  and "[ Γ |- m ~h n ▹ T ]" := (ConvNeuRedAlg Γ T m n)
  and "[ Γ |- t ≅ u : T ]" := (ConvTermAlg Γ T t u)
  and "[ Γ |- t ≅h u : T ]" := (ConvTermRedAlg Γ T t u)
  and "[ t ⤳ t' ]" := (OneRedAlg t t')
  and "[ t ⤳* t' ]" := (RedClosureAlg t t').

(** ** Typing *)

  (** Algorithmic typing is a parametrised by *any* conversion, so that we can use both typed and
    untyped conversion. *)
  Context {ta : tag} `{ConvType ta}.

  (** **** Type well-formation *)
  Inductive WfTypeAlg : context -> term -> Type :=
    | wfTypeU Γ l : [ Γ |- U l ]
    | wfTypeProd {Γ A B} :
      [Γ |- A ] ->
      [Γ,, A |- B] ->
      [Γ |- tProd A B]
    | wfTypeNat {Γ} :
      [Γ |- tNat]
    | wfTypeEmpty {Γ} :
        [Γ |- tEmpty]
    | wfTypeSig {Γ A B} :
      [Γ |- A ] ->
      [Γ,, A |- B] ->
      [Γ |- tSig A B]
    | wfTypeId {Γ A x y} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ |- y ◃ A] ->
      [Γ |- tId A x y]
    | wfTypeUnit {Γ} :
      [Γ |- tUnit]
    | wfTypeBool {Γ} :
      [Γ |- tBool]
    | wfTypeSum {Γ A B} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- tSum A B]
    | wfTypeEl {Γ l a} :
      [Γ |- a ▹h U l] ->
      [Γ |- tEl a]
  (** **** Type inference *)
  with InferAlg : context -> term -> term -> Type :=
    | infVar {Γ n decl} :
      in_ctx Γ n decl ->
      [Γ |- tRel n ▹ decl]
    | infLam {Γ} {A B t} :
      [ Γ |- A] ->
      [ Γ ,, A |- t ▹ B ] ->
      [ Γ |- tLambda A t ▹ tProd A B]
    | infApp {Γ} {f a A B} :
      [ Γ |- f ▹h tProd A B ] ->
      [ Γ |- a ◃ A ] ->
      [ Γ |- tApp f a ▹ B[a..] ]
    | infZero {Γ} :
      [Γ |- tZero ▹ tNat]
    | infSucc {Γ t} :
      [Γ |- t ▹h tNat] ->
      [Γ |- tSucc t ▹ tNat]
    | infNatElim {Γ P hz hs n} :
      [Γ |- n ▹h tNat] ->
      [Γ,, tNat |- P] ->
      [Γ |- hz ◃ P[tZero..]] ->
      [Γ |- hs ◃ elimSuccHypTy P] ->
      [Γ |- tNatElim P hz hs n ▹ P[n..]]
    | infEmptyElim {Γ P e} :
      [Γ |- e ▹h tEmpty] ->
      [Γ ,, tEmpty |- P ] ->
      [Γ |- tEmptyElim P e ▹ P[e..]]
    | infPair {Γ A B a b} :
      [ Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a ◃ A] ->
      [Γ |- b ◃ B[a..]] ->
      [Γ |- tPair A B a b ▹ tSig A B]
    | infFst {Γ A B p} :
      [Γ |- p ▹h tSig A B] ->
      [Γ |- tFst p ▹ A]
    | infSnd {Γ A B p} :
      [Γ |- p ▹h tSig A B] ->
      [Γ |- tSnd p ▹ B[(tFst p)..]]
    | infRefl {Γ A x} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ |- tRefl A x ▹ tId A x x]
    | infIdElim {Γ A x P hr y e} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr ◃ P[tRefl A x .: x..]] ->
      [Γ |- y ◃ A] ->
      [Γ |- e ◃ tId A x y] ->
      [Γ |- tIdElim A x P hr y e ▹ P[e .: y..]]
    | infTt {Γ} :
      [Γ |- tTt ▹ tUnit]
    | infTrue {Γ} :
      [Γ |- tTrue ▹ tBool]
    | infFalse {Γ} :
      [Γ |- tFalse ▹ tBool]
    | infBoolElim {Γ P ht hf b} :
      [Γ |- b ▹h tBool] ->
      [Γ ,, tBool |- P] ->
      [Γ |- ht ◃ P[tTrue..]] ->
      [Γ |- hf ◃ P[tFalse..]] ->
      [Γ |- tBoolElim P ht hf b ▹ P[b..]]
    | infInl {Γ A B a} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- a ◃ A] ->
      [Γ |- tInl A B a ▹ tSum A B]
    | infInr {Γ A B b} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- b ◃ B] ->
      [Γ |- tInr A B b ▹ tSum A B]
    | infSumElim {Γ A B P hl hr s} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, tSum A B |- P] ->
      [Γ ,, A |- hl ◃ P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr ◃ P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- s ◃ tSum A B] ->
      [Γ |- tSumElim A B P hl hr s ▹ P[s..]]
    | infcU {Γ l j} :
      j < l ->
      [Γ |- cU l j ▹ U l]
    | infcNat {Γ l} :
      [Γ |- cNat l ▹ U l]
    | infcEmpty {Γ l} :
      [Γ |- cEmpty l ▹ U l]
    | infcProd {Γ l a b} :
      [Γ |- a ▹h U l] ->
      [Γ ,, tEl a |- b ▹h U l] ->
      [Γ |- cProd a b ▹ U l]
    | infcSig {Γ l a b} :
      [Γ |- a ▹h U l] ->
      [Γ ,, tEl a |- b ▹h U l] ->
      [Γ |- cSig a b ▹ U l]
    | infcId {Γ l a x y} :
      [Γ |- a ▹h U l] ->
      [Γ |- x ◃ tEl a] ->
      [Γ |- y ◃ tEl a] ->
      [Γ |- cId a x y ▹ U l]
    | infcUnit {Γ l} :
      [Γ |- cUnit l ▹ U l]
    | infcBool {Γ l} :
      [Γ |- cBool l ▹ U l]
    | infcSum {Γ l a b} :
      [Γ |- a ▹h U l] ->
      [Γ |- b ▹h U l] ->
      [Γ |- cSum a b ▹ U l]
    | infcLift {Γ l a} :
      [Γ |- a ▹h U l] ->
      [Γ |- cLift a ▹ U (S l)]
  (** **** Inference of a type reduced to weak-head normal form*)
  with InferRedAlg : context -> term -> term -> Type :=
    | infRed {Γ t A A'} :
      [Γ |- t ▹ A ] ->
      [ A ⤳* A'] ->
      whnf A' ->
      [Γ |- t ▹h A']
  (** **** Type-checking *)
  with CheckAlg : context -> term -> term -> Type :=
    | checkConv {Γ t A A'} :
      [ Γ |- t ▹ A ] ->
      conv_type Γ A A' ->
      [ Γ |- t ◃ A' ]

  where "[ Γ |- A ]" := (WfTypeAlg Γ A)
  and "[ Γ |- t ▹ T ]" := (InferAlg Γ T t)
  and "[ Γ |- t ▹h T ]" := (InferRedAlg Γ T t)
  and "[ Γ |- t ◃ T ]" := (CheckAlg Γ T t).

  (** Context well-formation *)
  Inductive WfContextAlg : context -> Type :=
  | conNilAlg : [|- ε]
  | conConsAlg {Γ A} :
    [|- Γ] ->
    [ Γ |- A] ->
    [|- Γ,, A]
  where "[ |- Γ ]" := (WfContextAlg Γ).

End Definitions.
