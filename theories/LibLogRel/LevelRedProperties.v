(** The properties of neutral conversion and typed reduction that the
    logical relation asks of a typing instance of a system whose
    universes are a hierarchy of codes à la Tarski, generic over the
    terms: the neutral conversion of J and of lifts, the reduction of
    decodings, and the reductions of J and of lifts; and the first
    consequence of the reduction of decodings, redtywf_el. D3, D5 and
    D5-Ind name the classes for their terms in their
    GenericTypingBundle.v, and D5 and D5-Ind add the classes of their
    unit, booleans and sums (LibLogRel.SumRedProperties).

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d, through D3's
    GenericTypingBundle.v, whose classes ConvNeuLevelProperties,
    RedTypeElProperties and RedTermLevelProperties these are, and D3's
    GenericConsequences.v, whose lemma redtywf_el this is, with the
    terms made a parameter and the formers found by instance resolution
    (LibLogRel.TermFormers, LibLogRel.LevelFormers), and redtywf_el's
    proof by gen_typing written with the fields it uses. The codes,
    decodings and lifts, which replace LogRel-Coq's universe à la
    Russell, were written in D3.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers LevelFormers JudgmentNotations
  GenericJudgments LevelTypingProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section LevelRedProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {whne : term -> Type}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{Rel : HasRel term} `{Nat : HasNat term} `{Empty : HasEmpty term}
    `{Prod : HasProd term} `{Sig : HasSig term} `{Id : HasId term}
    `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{CU : HasCU term} `{CNat : HasCNat term} `{CEmpty : HasCEmpty term}
    `{CProd : HasCProd term} `{CSig : HasCSig term} `{CId : HasCId term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvNeuLevelProperties :=
  {
    convneu_IdElim {Γ : list term} {A A' x x' P P' hr hr' y y' e e'} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[Refl A x .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : Id A x y] ->
      [Γ |- IdElim A x P hr y e ~ IdElim A' x' P' hr' y' e' : P[e .: y..]];
    convneu_lift {Γ : list term} {l n n'} :
      [Γ |- n ~ n' : Sort l] ->
      [Γ |- Lift n ~ Lift n' : Sort (S l)] ;
  }.

  Class RedTypeElProperties :=
  {
    redty_el {Γ : list term} {l a a'} :
      [ Γ |- a ⤳* a' : Sort l] -> [Γ |- El a ⤳* El a' ] ;
    redty_elU {Γ : list term} {l j} :
      [|- Γ] -> j < l -> [Γ |- El (CU l j) ⤳* Sort j] ;
    redty_elNat {Γ : list term} {l} :
      [|- Γ] -> [Γ |- El (CNat l) ⤳* Nat] ;
    redty_elEmpty {Γ : list term} {l} :
      [|- Γ] -> [Γ |- El (CEmpty l) ⤳* Empty] ;
    redty_elProd {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- El (CProd a b) ⤳* Prod (El a) (El b)] ;
    redty_elSig {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- El (CSig a b) ⤳* Sig (El a) (El b)] ;
    redty_elId {Γ : list term} {l a x y} :
      [Γ |- a : Sort l] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
      [Γ |- El (CId a x y) ⤳* Id (El a) x y] ;
    redty_elLift {Γ : list term} {l n} :
      [Γ |- n : Sort l] -> whne n ->
      [Γ |- El (Lift n) ⤳* El n] ;
  }.

  Class RedTermLevelProperties :=
  {
    redtm_idElimRefl {Γ : list term} {A x P hr y A' z} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
      [Γ |- hr : P[Refl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- A'] ->
      [Γ |- z : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ y : A] ->
      [Γ |- x ≅ z : A] ->
      [Γ |- IdElim A x P hr y (Refl A' z) ⤳* hr : P[Refl A' z .: y..]];
    redtm_idElim {Γ : list term} {A x P hr y e e'} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
      [Γ |- hr : P[Refl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e ⤳* e' : Id A x y] ->
      [Γ |- IdElim A x P hr y e ⤳* IdElim A x P hr y e' : P[e .: y..]];
    redtm_lift {Γ : list term} {l a a'} :
      [Γ |- a ⤳* a' : Sort l] ->
      [Γ |- Lift a ⤳* Lift a' : Sort (S l)] ;
    redtm_liftU {Γ : list term} {l j} :
      [|- Γ] -> j < l ->
      [Γ |- Lift (CU l j) ⤳* CU (S l) j : Sort (S l)] ;
    redtm_liftNat {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- Lift (CNat l) ⤳* CNat (S l) : Sort (S l)] ;
    redtm_liftEmpty {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- Lift (CEmpty l) ⤳* CEmpty (S l) : Sort (S l)] ;
    redtm_liftProd {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- Lift (CProd a b) ⤳* CProd (Lift a) (Lift b) : Sort (S l)] ;
    redtm_liftSig {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- Lift (CSig a b) ⤳* CSig (Lift a) (Lift b) : Sort (S l)] ;
    redtm_liftId {Γ : list term} {l a x y} :
      [Γ |- a : Sort l] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
      [Γ |- Lift (CId a x y) ⤳* CId (Lift a) x y : Sort (S l)] ;
  }.

End LevelRedProperties.

(** ** The reduction of decodings, well formed *)

Section LevelRedConsequences.

  Context {term : Set} {whne : term -> Type}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{Nat : HasNat term} `{Empty : HasEmpty term} `{Prod : HasProd term}
    `{Sig : HasSig term} `{Id : HasId term}
    `{CU : HasCU term} `{CNat : HasCNat term} `{CEmpty : HasCEmpty term}
    `{CProd : HasCProd term} `{CSig : HasCSig term} `{CId : HasCId term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfTypeLevelProperties (term := term) (ta := ta)}
    `{!RedTypeElProperties (term := term) (whne := whne) (ta := ta)}.

  Lemma redtywf_el {Γ : list term} {l a a'} :
      [ Γ |- a :⤳*: a' : Sort l] -> [Γ |- El a :⤳*: El a' ].
  Proof.
    intros []; constructor; [eapply wft_el | eapply redty_el]; eassumption.
  Qed.

End LevelRedConsequences.
