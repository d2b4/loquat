(** Reducibility of D5's universes: a type reducible as the universe
    [U j] below the current level, and the reducible equality of its
    terms, which are codes whose decodings are reducibly convertible at
    level [j] (URedTmEq, UCodeEq). For every [n] the [n]-fold lifts of
    related codes reduce to convertible codes of [U (n + j)], and the
    decodings of their lifts, any number of times on each side, are
    related at level [j]: the decoding of a lifted Π code reduces
    through the lifts of its parts, whose reductions the generic
    interface gives only after subject reduction.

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
    decodings related at the lower level. The lifts of the codes, which
    neither development has, are recorded in the universe case and
    written here.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Prelude, Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Prelude.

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

  (** Two terms of [U j] reduce to convertible codes. *)
  Inductive UCodeEq (j : nat) (Γ : context) (t u : term) : Prop :=
  | Build_UCodeEq (redL : URedTm j Γ t) (redR : URedTm j Γ u)
      (eq : [Γ |- redL.(URedTm_te _ _ _) ≅ redR.(URedTm_te _ _ _) : U j]).

  (** Two terms of [U j] are reducibly equal when their [n]-fold lifts
      reduce to convertible codes of [U (n + j)] for every [n], and the
      decodings of their lifts, any number of times on each side, are
      reducibly convertible by [rec], the relation of level [j], at
      some term relation. The lifts are recorded because the decoding
      of a lifted code reduces through the lifts of its parts, which
      the decoding of the code alone does not reach. *)
  Inductive URedTmEq (rec : RedRel) (j : nat) (Γ : context) (t u : term)
    : Prop :=
  | Build_URedTmEq
      (code : forall n, UCodeEq (n + j) Γ (lifts n t) (lifts n u))
      (rel : forall n m, exists R, rec Γ (tEl (lifts n t)) (tEl (lifts m u)) R).

  Lemma URedTmEq_code {rec j Γ t u} :
    URedTmEq rec j Γ t u -> UCodeEq j Γ t u.
  Proof. intros [code _]; exact (code 0). Qed.

End Universe.

Arguments URedTy_level {_ _ _ _ _ _ _} _.
Arguments URedTy_lt {_ _ _ _ _ _ _} _.
Arguments URedTy_redL {_ _ _ _ _ _ _} _.
Arguments URedTy_redR {_ _ _ _ _ _ _} _.
