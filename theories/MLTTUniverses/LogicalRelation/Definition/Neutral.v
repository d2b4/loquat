(** Reducibility of D3's neutral types: types that reduce to decodings
    of neutral codes, and the reducible equality of their terms, which
    reduce to neutrals convertible as neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d, its
    neRedTy and neRedTmEq, with a neutral type the decoding of a neutral
    code that is not a lift, and neutral conversion of the codes at a
    universe in place of that of the types.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.

Section Neutral.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** [A] and [B] reduce to the decodings of the codes [tyL] and [tyR],
      neither of them a lift, which are convertible as neutrals at some
      universe. The decoding of a lifted code reduces further, so the
      decodings are in weak-head normal form when the codes are
      neutral, which their neutral conversion gives. *)
  Record neRedTy (Γ : context) (A B : term) : Set := {
    neRedTy_tyL : term ;
    neRedTy_tyR : term ;
    neRedTy_redL : [Γ |- A :⤳*: tEl neRedTy_tyL] ;
    neRedTy_redR : [Γ |- B :⤳*: tEl neRedTy_tyR] ;
    neRedTy_liftL : isLift neRedTy_tyL = false ;
    neRedTy_liftR : isLift neRedTy_tyR = false ;
    neRedTy_level : nat ;
    neRedTy_eq : [Γ |- neRedTy_tyL ~ neRedTy_tyR : U neRedTy_level] ;
  }.

  (** Two terms of a neutral type [ty] are reducibly equal when they
      reduce to neutrals convertible as neutrals at [ty]. *)
  Inductive neRedTmEq (Γ : context) (ty t u : term) : Prop :=
  | Build_neRedTmEq (termL termR : term)
      (redL : [Γ |- t :⤳*: termL : ty])
      (redR : [Γ |- u :⤳*: termR : ty])
      (eq : [Γ |- termL ~ termR : ty]).

  (** The neutral type on the left. *)
  Definition neRedTy_ty {Γ A B} (neA : neRedTy Γ A B) : term :=
    tEl (neRedTy_tyL Γ A B neA).

End Neutral.
