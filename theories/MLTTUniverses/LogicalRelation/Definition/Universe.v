(** Reducibility of D3's universes: a type reducible as the universe
    [U j] below the current level, and the reducible equality of its
    terms, which are codes whose decodings are reducibly convertible at
    level [j].

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Universe.v at commit 9ca549d,
    its URedTy, URedTm and URedTmEq, with the universe's level a field
    of URedTy, codes in place of types as its terms, and their
    decodings related by the relation of the lower level; and McTT
    (Jang, Gaulin, Hu and Pientka, McTT: A Verified Kernel for a Proof
    Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3, whose
    universe case relates two codes when some relation makes their
    decodings related at the lower level.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Prelude, Stdlib.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Prelude.

Section Universe.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** [A] and [B] both reduce to the universe [U level], and [level] is
      below the level [l] of the relation. *)
  Record URedTy (l : nat) (Γ : context) (A B : term) : Set := {
    URedTy_level : nat ;
    URedTy_lt : URedTy_level < l ;
    URedTy_redL : [Γ |- A :⤳*: U URedTy_level] ;
    URedTy_redR : [Γ |- B :⤳*: U URedTy_level] ;
  }.

  (** A term of [U j] reduces to a code in weak-head normal form. *)
  Record URedTm (j : nat) (Γ : context) (t : term) : Set := {
    URedTm_te : term ;
    URedTm_red : [Γ |- t :⤳*: URedTm_te : U j] ;
    URedTm_code : isCode URedTm_te ;
  }.

  (** Two terms of [U j] are reducibly equal when they reduce to
      convertible codes and their decodings are reducibly convertible
      by [rec], the relation of level [j], at some term relation. *)
  Inductive URedTmEq (rec : RedRel) (j : nat) (Γ : context) (t u : term)
    : Prop :=
  | Build_URedTmEq (redL : URedTm j Γ t) (redR : URedTm j Γ u)
      (eq : [Γ |- redL.(URedTm_te _ _ _) ≅ redR.(URedTm_te _ _ _) : U j])
      (rel : exists R, rec Γ (tEl t) (tEl u) R).

End Universe.

Arguments URedTy_level {_ _ _ _ _ _ _} _.
Arguments URedTy_lt {_ _ _ _ _ _ _} _.
Arguments URedTy_redL {_ _ _ _ _ _ _} _.
Arguments URedTy_redR {_ _ _ _ _ _ _} _.
