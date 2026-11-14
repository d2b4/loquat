(** The reducibility of neutral types and of terms at them, in Prop,
    for the logical relations of D3 and D5, generic over the terms:
    types that reduce to decodings of neutral codes, and the reducible
    equality of their terms, which reduce to neutrals convertible as
    neutrals. Each of those systems' LogicalRelation/Definition/Neutral.v
    re-exports these and names them for its decoding, lifts and
    universes.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d, its
    neRedTy and neRedTmEq, with a neutral type the decoding of a neutral
    code that is not a lift, each code neutral at some universe, and the
    decodings convertible. The codes' universes may differ, so their
    neutral conversion at one universe would not compose. Moved here
    from the copies of D3's LogicalRelation/Definition/Neutral.v in
    MLTTUniverses and MLTTTarget, with the terms made a parameter and
    the decoding, the test for a lift and the universes made implicit
    arguments.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.

Section Neutral.
  Context {term : Set} {El : term -> term} {isLift : term -> bool} {U : nat -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** [A] and [B] reduce to the decodings of the codes [tyL] and [tyR],
      neither of them a lift, each neutral at some universe, and the
      decodings are convertible. The decoding of a lifted code reduces
      further, so the decodings are in weak-head normal form when the
      codes are neutral, which their neutral conversion gives. *)
  Record neRedTy (Γ : list term) (A B : term) : Set := {
    neRedTy_tyL : term ;
    neRedTy_tyR : term ;
    neRedTy_redL : [Γ |- A :⤳*: El neRedTy_tyL] ;
    neRedTy_redR : [Γ |- B :⤳*: El neRedTy_tyR] ;
    neRedTy_liftL : isLift neRedTy_tyL = false ;
    neRedTy_liftR : isLift neRedTy_tyR = false ;
    neRedTy_levelL : nat ;
    neRedTy_neL : [Γ |- neRedTy_tyL ~ neRedTy_tyL : U neRedTy_levelL] ;
    neRedTy_levelR : nat ;
    neRedTy_neR : [Γ |- neRedTy_tyR ~ neRedTy_tyR : U neRedTy_levelR] ;
    neRedTy_eq : [Γ |- El neRedTy_tyL ≅ El neRedTy_tyR] ;
  }.

  (** Two terms of a neutral type [ty] are reducibly equal when they
      reduce to neutrals convertible as neutrals at [ty]. *)
  Inductive neRedTmEq (Γ : list term) (ty t u : term) : Prop :=
  | Build_neRedTmEq (termL termR : term)
      (redL : [Γ |- t :⤳*: termL : ty])
      (redR : [Γ |- u :⤳*: termR : ty])
      (eq : [Γ |- termL ~ termR : ty]).

  (** The neutral type on the left. *)
  Definition neRedTy_ty {Γ A B} (neA : neRedTy Γ A B) : term :=
    El (neRedTy_tyL Γ A B neA).

End Neutral.
